//! Loaded `.g4` grammar and `.asdl` schema environment.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use dbt_antlr_codegen::inspect::{
    self, InspectedParser, ParserRule, SourceSpan as G4SourceSpan, TokenInfo,
};
use dbt_asdl::codegen::rust::{self as asdl_rust, RustLayout, TypeInfo};
use dbt_asdl::schema::{self as asdl_schema, BUILTIN_TYPES, Module};
use miette::{NamedSource, SourceSpan};

use crate::ast::owned::Spec;
use crate::diag::{CompileError, RelatedSpan};

/// ANTLR EOF token type ID (`-1`).
pub const TOKEN_EOF: i32 = -1;

/// Loaded and indexed `.g4` parser grammar schema.
#[derive(Debug)]
pub struct GrammarSchema {
    /// Compiled parser inspection output (rules, tokens, and `ParserModel`).
    pub parser: InspectedParser,
    /// Canonical paths of all `.g4` and `.tokens` files read during grammar loading.
    pub input_paths: Vec<PathBuf>,
    /// Loaded `.g4` source buffers indexed by [`G4SourceSpan::source_index`].
    pub sources: Vec<Arc<NamedSource<String>>>,
    /// Map from parser rule name to index in `parser.rules`.
    pub rule_by_name: HashMap<String, usize>,
    /// Map from symbolic token name (and `"EOF"`) to token type ID.
    pub token_by_name: HashMap<String, i32>,
    /// Map from token type ID to display name (including `-1 => "EOF"`).
    pub token_name_by_id: HashMap<i32, String>,
    /// Map from token type ID to full [`TokenInfo`].
    pub token_info_by_id: HashMap<i32, TokenInfo>,
    /// Map from token type ID to emitted Rust constant identifier (without module prefix).
    pub token_const_by_id: HashMap<i32, String>,
}

impl GrammarSchema {
    /// Compiles and indexes a `.g4` parser grammar (automatically resolving `tokenVocab` lexers).
    pub fn load(
        grammar_path: &Path,
        library_dirs: &[PathBuf],
        display_base: Option<&Path>,
    ) -> Result<Self, CompileError> {
        let inspected =
            inspect::inspect_grammar(grammar_path, library_dirs).map_err(|err| {
                CompileError::Schema {
                    message: format!(
                        "failed to inspect grammar `{}`: {err}",
                        display_path(grammar_path, display_base)
                    ),
                    help: Some(
                        "verify the grammar path and any `tokenVocab` lexer grammar in the same directory or library search paths"
                            .to_owned(),
                    ),
                }
            })?;

        let parser = inspected
            .parsers
            .into_iter()
            .next()
            .ok_or_else(|| CompileError::Schema {
                message: format!(
                    "grammar `{}` contains no parser grammar",
                    display_path(grammar_path, display_base)
                ),
                help: Some(
                    "point the `from \"...\"` clause to a parser or combined `.g4` grammar"
                        .to_owned(),
                ),
            })?;

        let sources = inspected
            .sources
            .into_iter()
            .map(|src| {
                let name = display_path(&src.logical_path, display_base);
                Arc::new(NamedSource::new(name, src.text))
            })
            .collect();

        let rule_by_name = parser
            .rules
            .iter()
            .map(|r| (r.name.clone(), r.index))
            .collect();

        let mut token_by_name = HashMap::with_capacity(parser.tokens.len() + 1);
        let mut token_name_by_id = HashMap::with_capacity(parser.tokens.len() + 1);
        let mut token_info_by_id = HashMap::with_capacity(parser.tokens.len());

        token_by_name.insert("EOF".to_owned(), TOKEN_EOF);
        token_name_by_id.insert(TOKEN_EOF, "EOF".to_owned());

        for tok in &parser.tokens {
            token_info_by_id.insert(tok.number, tok.clone());
            if let Some(name) = &tok.name {
                token_by_name.insert(name.clone(), tok.number);
                token_name_by_id.insert(tok.number, name.clone());
            } else if let Some(lit) = &tok.literal {
                token_name_by_id.insert(tok.number, lit.clone());
            } else {
                token_name_by_id.insert(tok.number, format!("TOK({})", tok.number));
            }
        }

        let grammar_prefix = &parser.model.grammar_name;
        let mut token_const_by_id = HashMap::with_capacity(parser.model.tokens.len() + 1);
        token_const_by_id.insert(TOKEN_EOF, format!("{grammar_prefix}_EOF"));
        for tc in &parser.model.tokens {
            token_const_by_id.insert(tc.value, format!("{grammar_prefix}_{}", tc.key));
        }

        Ok(Self {
            parser,
            input_paths: inspected.input_paths,
            sources,
            rule_by_name,
            token_by_name,
            token_name_by_id,
            token_info_by_id,
            token_const_by_id,
        })
    }

    /// Returns a parser rule by name.
    #[must_use]
    pub fn rule_by_name(&self, name: &str) -> Option<&ParserRule> {
        self.rule_by_name
            .get(name)
            .and_then(|&idx| self.parser.rules.get(idx))
    }

    /// Returns a parser rule by index.
    #[must_use]
    pub fn rule(&self, index: usize) -> &ParserRule {
        &self.parser.rules[index]
    }

    /// Returns the token type ID for a symbolic token name (or `"EOF"`).
    #[must_use]
    pub fn token_id(&self, name: &str) -> Option<i32> {
        self.token_by_name.get(name).copied()
    }

    /// Returns a human-readable label for a token type ID.
    #[must_use]
    pub fn token_label(&self, token_type: i32) -> String {
        self.token_name_by_id
            .get(&token_type)
            .cloned()
            .unwrap_or_else(|| format!("TOK({token_type})"))
    }

    /// Returns the emitted Rust token constant name (for example `MiniSqlParser_PLUS`).
    #[must_use]
    pub fn token_const(&self, token_type: i32) -> String {
        self.token_const_by_id
            .get(&token_type)
            .cloned()
            .unwrap_or_else(|| token_type.to_string())
    }

    /// Returns `true` when `token_type` carries dynamic lexical content rather than one fixed literal.
    #[must_use]
    pub fn is_value_token(&self, token_type: i32) -> bool {
        if token_type == TOKEN_EOF {
            return false;
        }
        self.token_info_by_id
            .get(&token_type)
            .is_some_and(|info| info.literal.is_none())
    }

    /// Returns `true` when the generated Rust parser emits an `@alt` `*ContextAll` enum for `rule_idx`.
    #[must_use]
    pub fn has_alt_labels(&self, rule_idx: usize) -> bool {
        !self.parser.model.funcs[rule_idx].alt_label_ctxs.is_empty()
    }

    /// Returns the Rust context type name for `rule_idx` (for example `ExprContextAll`).
    #[must_use]
    pub fn context_all_type(&self, rule_idx: usize) -> String {
        format!("{}All", self.parser.model.funcs[rule_idx].ctx_type)
    }

    /// Returns the Rust `NodeKind` variant name for `rule_idx` (for example `ExprContext`).
    #[must_use]
    pub fn node_kind_variant(&self, rule_idx: usize) -> &str {
        &self.parser.model.funcs[rule_idx].ctx_type
    }

    /// Returns the Rust `NodeKind` enum name (for example `MiniSqlParserNodeKind`).
    #[must_use]
    pub fn node_kind_enum(&self) -> String {
        format!("{}NodeKind", self.parser.model.name)
    }

    /// Returns the Rust variant name inside `<Rule>ContextAll` for an authored `#altLabel`.
    #[must_use]
    pub fn alt_variant_name(&self, rule_idx: usize, alt_label: &str) -> Option<&str> {
        self.parser.model.funcs[rule_idx]
            .alt_label_ctxs
            .iter()
            .find(|ctx| ctx.derived_from_name == alt_label)
            .map(|ctx| ctx.escaped_name.as_str())
    }

    /// Builds a [`RelatedSpan`] pointing into a loaded `.g4` source file.
    #[must_use]
    pub fn related_span(
        &self,
        span: G4SourceSpan,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> Option<RelatedSpan> {
        let src = self.sources.get(span.source_index)?;
        let len = span.end.saturating_sub(span.start);
        Some(RelatedSpan {
            message: message.into(),
            src: Arc::clone(src),
            span: SourceSpan::new(span.start.into(), len),
            label: label.into(),
        })
    }
}

/// Resolution target for an ASDL constructor name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorTarget {
    /// Defining ASDL type name (for example `expr` or `file`).
    pub type_name: String,
    /// Constructor index inside `TypeInfo::constructors`, or `None` for a product type.
    pub ctor_index: Option<usize>,
}

/// Loaded and indexed `.asdl` target AST schema.
#[derive(Debug)]
pub struct AsdlSchema {
    /// Parsed ASDL module.
    pub module: Module,
    /// Validated Rust layout metadata computed by `dbt-asdl`.
    pub layout: RustLayout,
    /// Canonical path to the `.asdl` file (for `cargo:rerun-if-changed`).
    pub asdl_path: PathBuf,
    /// Named source buffer of the `.asdl` file for secondary diagnostics.
    pub source: Arc<NamedSource<String>>,
    /// Map from constructor or product Rust name (for example `BinaryOp`, `File`) to targets.
    pub ctors_by_name: HashMap<String, Vec<CtorTarget>>,
    /// Whether the ASDL module defines a `span` type.
    pub has_span_type: bool,
}

impl AsdlSchema {
    /// Reads, checks, and analyzes an `.asdl` schema file.
    pub fn load(
        asdl_path: &Path,
        expected_module: Option<&str>,
        display_base: Option<&Path>,
    ) -> Result<Self, CompileError> {
        let display = display_path(asdl_path, display_base);
        let text = std::fs::read_to_string(asdl_path).map_err(|source| CompileError::Io {
            path: display.clone(),
            source,
        })?;
        let module = asdl_schema::parse_str(&text).map_err(|err| CompileError::Schema {
            message: format!("failed to parse ASDL schema `{display}`: {err}"),
            help: None,
        })?;
        if let Err(errs) = asdl_schema::check_with_builtins(&module, BUILTIN_TYPES) {
            return Err(CompileError::Schema {
                message: format!(
                    "ASDL schema `{display}` failed validation: {}",
                    errs.join("; ")
                ),
                help: None,
            });
        }
        if let Some(expected) = expected_module
            && module.name != expected
        {
            return Err(CompileError::Schema {
                message: format!(
                    "ASDL module mismatch: `.lower` expects `{expected}`, but `{display}` declares `module {}`",
                    module.name
                ),
                help: Some(format!(
                    "change the header to `to {} in ...` or point to the matching `.asdl` file",
                    module.name
                )),
            });
        }

        let layout = asdl_rust::analyze(&module, &display).map_err(|err| CompileError::Schema {
            message: format!("failed to analyze Rust layout for `{display}`: {err}"),
            help: None,
        })?;

        let mut ctors_by_name: HashMap<String, Vec<CtorTarget>> = HashMap::new();
        for type_name in &layout.order {
            let info = &layout.types[type_name];
            match info.kind {
                asdl_rust::InfoKind::Product => {
                    ctors_by_name
                        .entry(info.rust.clone())
                        .or_default()
                        .push(CtorTarget {
                            type_name: type_name.clone(),
                            ctor_index: None,
                        });
                }
                asdl_rust::InfoKind::SimpleSum | asdl_rust::InfoKind::CompoundSum => {
                    for (idx, ctor) in info.constructors.iter().enumerate() {
                        let rust_ctor = asdl_rust::camel(&ctor.name);
                        ctors_by_name
                            .entry(ctor.name.clone())
                            .or_default()
                            .push(CtorTarget {
                                type_name: type_name.clone(),
                                ctor_index: Some(idx),
                            });
                        if rust_ctor != ctor.name {
                            ctors_by_name
                                .entry(rust_ctor)
                                .or_default()
                                .push(CtorTarget {
                                    type_name: type_name.clone(),
                                    ctor_index: Some(idx),
                                });
                        }
                    }
                }
            }
        }

        let has_span_type = layout.get("span").is_some();
        let canonical =
            std::fs::canonicalize(asdl_path).unwrap_or_else(|_| asdl_path.to_path_buf());
        let source = Arc::new(NamedSource::new(display, text));

        Ok(Self {
            module,
            layout,
            asdl_path: canonical,
            source,
            ctors_by_name,
            has_span_type,
        })
    }

    /// Returns the [`TypeInfo`] for an ASDL type name.
    #[must_use]
    pub fn type_info(&self, name: &str) -> Option<&TypeInfo> {
        self.layout.get(name)
    }

    /// Returns `true` when `name` is a known built-in ASDL primitive.
    #[must_use]
    pub fn is_builtin(name: &str) -> bool {
        asdl_rust::builtin_rust_type(name).is_some()
    }

    /// Returns all fields (shared `attributes` followed by constructor or product fields) for a target.
    #[must_use]
    pub fn fields_of(&self, target: &CtorTarget) -> Vec<asdl_schema::Field> {
        let info = &self.layout.types[&target.type_name];
        let mut fields = info.attributes.clone();
        match target.ctor_index {
            None => fields.extend(info.fields.iter().cloned()),
            Some(idx) => fields.extend(info.constructors[idx].fields.iter().cloned()),
        }
        fields
    }

    /// Returns all ASDL targets matching `ctor_name`, without filtering by expected type.
    #[must_use]
    pub fn all_ctors(&self, ctor_name: &str) -> &[CtorTarget] {
        self.ctors_by_name.get(ctor_name).map_or(&[], Vec::as_slice)
    }

    /// Looks up targets matching `ctor_name`, narrowed strictly to `expected_type` when provided.
    #[must_use]
    pub fn resolve_ctor(&self, ctor_name: &str, expected_type: Option<&str>) -> Vec<CtorTarget> {
        let Some(all) = self.ctors_by_name.get(ctor_name) else {
            return Vec::new();
        };
        if let Some(ty) = expected_type {
            return all.iter().filter(|t| t.type_name == ty).cloned().collect();
        }
        all.clone()
    }
}

/// Combined `.g4` and `.asdl` schema environment for one `.lower` specification.
#[derive(Debug)]
pub struct SchemaEnv {
    /// Loaded parser grammar schema.
    pub grammar: GrammarSchema,
    /// Loaded target ASDL schema.
    pub asdl: AsdlSchema,
}

impl SchemaEnv {
    /// Loads both schemas referenced by `spec`, resolving relative paths against `base_dir`.
    pub fn load_for_spec(
        spec: &Spec,
        base_dir: &Path,
        grammar_override: Option<&Path>,
        asdl_override: Option<&Path>,
        library_dirs: &[PathBuf],
    ) -> Result<Self, CompileError> {
        let grammar_path = match grammar_override {
            Some(p) => p.to_path_buf(),
            None => resolve_relative(base_dir, spec.grammar_path.as_ref()),
        };
        let asdl_path = match asdl_override {
            Some(p) => p.to_path_buf(),
            None => resolve_relative(base_dir, spec.asdl_path.as_ref()),
        };

        let grammar = GrammarSchema::load(&grammar_path, library_dirs, Some(base_dir))?;
        let asdl = AsdlSchema::load(&asdl_path, Some(spec.asdl_module.as_str()), Some(base_dir))?;
        Ok(Self { grammar, asdl })
    }

    /// Returns all canonical filesystem inputs read while loading schemas (for `cargo:rerun-if-changed`).
    #[must_use]
    pub fn input_paths(&self) -> Vec<PathBuf> {
        let mut paths = self.grammar.input_paths.clone();
        if !paths.contains(&self.asdl.asdl_path) {
            paths.push(self.asdl.asdl_path.clone());
        }
        paths
    }
}

fn resolve_relative(base_dir: &Path, raw: &str) -> PathBuf {
    let p = Path::new(raw);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        base_dir.join(p)
    }
}

fn display_path(path: &Path, base: Option<&Path>) -> String {
    if let Some(base) = base
        && let Ok(rel) = path.strip_prefix(base)
    {
        return rel.display().to_string();
    }
    path.file_name().map_or_else(
        || path.display().to_string(),
        |f| f.to_string_lossy().into_owned(),
    )
}
