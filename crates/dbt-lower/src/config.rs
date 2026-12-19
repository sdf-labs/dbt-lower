//! High-level compilation driver and `build.rs` [`Config`] builder.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use miette::NamedSource;

use crate::diag::{CompileError, CompilerDiagnostic, DiagCollector, ParseError};
use crate::emit_rust::{EmitOptions, emit_rust};
use crate::exhaustiveness;
use crate::footprint::{AsdlFootprint, extract_footprint};
use crate::frontend;
use crate::ir::build_ir;
use crate::projection::ProjectedCst;
use crate::schemas::SchemaEnv;
use crate::sema;

/// Successful result of checking a `.lower` specification.
#[derive(Debug)]
pub struct CheckOutput {
    /// Non-fatal warnings (for example dead match or rule arms).
    pub warnings: Vec<CompilerDiagnostic>,
    /// All canonical input files read (`.lower`, `.g4`, `tokenVocab` lexer `.g4`, `.asdl`).
    pub input_paths: Vec<PathBuf>,
}

/// Successful result of compiling a `.lower` specification to Rust source.
#[derive(Debug)]
pub struct CompileOutput {
    /// Generated Rust lowering module source code.
    pub rust_code: String,
    /// Non-fatal warnings collected during checking.
    pub warnings: Vec<CompilerDiagnostic>,
    /// All canonical input files read (for `cargo:rerun-if-changed`).
    pub input_paths: Vec<PathBuf>,
}

/// Successful result of extracting the static ASDL footprint of a `.lower` specification.
#[derive(Debug)]
pub struct FootprintOutput {
    /// Static ASDL constructor and populated-field footprint.
    pub footprint: AsdlFootprint,
    /// Non-fatal warnings collected during checking.
    pub warnings: Vec<CompilerDiagnostic>,
    /// All canonical input files read (for `cargo:rerun-if-changed`).
    pub input_paths: Vec<PathBuf>,
}

/// Builder configuring `.lower` checking and Rust code generation (including `build.rs` use).
#[derive(Clone, Debug)]
pub struct Config {
    spec_path: PathBuf,
    out_file: Option<PathBuf>,
    footprint_file: Option<PathBuf>,
    parser_mod: String,
    asdl_mod: String,
    grammar_path: Option<PathBuf>,
    asdl_path: Option<PathBuf>,
    library_dirs: Vec<PathBuf>,
    emit_rerun_if_changed: bool,
}

impl Config {
    /// Creates a new configuration targeting `spec_path`.
    #[must_use]
    pub fn new(spec_path: impl Into<PathBuf>) -> Self {
        Self {
            spec_path: spec_path.into(),
            out_file: None,
            footprint_file: None,
            parser_mod: "super::parser".to_owned(),
            asdl_mod: "super::ast::arena".to_owned(),
            grammar_path: None,
            asdl_path: None,
            library_dirs: Vec::new(),
            emit_rerun_if_changed: false,
        }
    }

    /// Sets the output `.rs` file path for [`Config::generate`].
    #[must_use]
    pub fn out_file(mut self, path: impl Into<PathBuf>) -> Self {
        self.out_file = Some(path.into());
        self
    }

    /// Sets an optional output JSON path for the static [`AsdlFootprint`] written during
    /// [`Config::generate`].
    #[must_use]
    pub fn footprint_file(mut self, path: impl Into<PathBuf>) -> Self {
        self.footprint_file = Some(path.into());
        self
    }

    /// Sets the Rust module path of the generated `dbt-antlr` parser (default `super::parser`).
    #[must_use]
    pub fn parser_mod(mut self, mod_path: impl Into<String>) -> Self {
        self.parser_mod = mod_path.into();
        self
    }

    /// Sets the Rust module path of the generated `dbt-asdl` arena types (default `super::ast::arena`).
    #[must_use]
    pub fn asdl_mod(mut self, mod_path: impl Into<String>) -> Self {
        self.asdl_mod = mod_path.into();
        self
    }

    /// Overrides the `.g4` parser grammar path from the `.lower` header.
    #[must_use]
    pub fn grammar_path(mut self, path: impl Into<PathBuf>) -> Self {
        self.grammar_path = Some(path.into());
        self
    }

    /// Overrides the `.asdl` schema path from the `.lower` header.
    #[must_use]
    pub fn asdl_path(mut self, path: impl Into<PathBuf>) -> Self {
        self.asdl_path = Some(path.into());
        self
    }

    /// Adds a search directory for `tokenVocab` lexer grammars or imported `.g4` files.
    #[must_use]
    pub fn library_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.library_dirs.push(dir.into());
        self
    }

    /// Enables emitting `cargo:rerun-if-changed=...` lines on stdout during [`Config::generate`].
    #[must_use]
    pub fn emit_rerun_if_changed(mut self, enable: bool) -> Self {
        self.emit_rerun_if_changed = enable;
        self
    }

    /// Parses, type-checks, and exhaustiveness-checks the specification without writing files.
    pub fn check(&self) -> Result<CheckOutput, CompileError> {
        let (source_name, src, base_dir) = self.read_spec_file()?;
        let out = compile_str_inner(
            &source_name,
            &src,
            &base_dir,
            self.grammar_path.as_deref(),
            self.asdl_path.as_deref(),
            &self.library_dirs,
            None,
        )?;
        let mut input_paths = out.input_paths;
        let canonical_spec =
            std::fs::canonicalize(&self.spec_path).unwrap_or_else(|_| self.spec_path.clone());
        if !input_paths.contains(&canonical_spec) {
            input_paths.insert(0, canonical_spec);
        }
        Ok(CheckOutput {
            warnings: out.warnings,
            input_paths,
        })
    }

    /// Compiles the specification to Rust source code in memory.
    pub fn compile(&self) -> Result<CompileOutput, CompileError> {
        let (source_name, src, base_dir) = self.read_spec_file()?;
        let spec_file_name = self
            .spec_path
            .file_name()
            .map_or_else(|| source_name.clone(), |f| f.to_string_lossy().into_owned());
        let emit_opts = EmitOptions {
            spec_file_name,
            parser_mod: self.parser_mod.clone(),
            asdl_mod: self.asdl_mod.clone(),
        };
        let mut out = compile_str_inner(
            &source_name,
            &src,
            &base_dir,
            self.grammar_path.as_deref(),
            self.asdl_path.as_deref(),
            &self.library_dirs,
            Some(&emit_opts),
        )?;
        let canonical_spec =
            std::fs::canonicalize(&self.spec_path).unwrap_or_else(|_| self.spec_path.clone());
        if !out.input_paths.contains(&canonical_spec) {
            out.input_paths.insert(0, canonical_spec);
        }
        Ok(out)
    }

    /// Compiles the specification and writes the generated Rust file to [`Config::out_file`].
    ///
    /// When [`Config::footprint_file`] is set, also writes the checked [`AsdlFootprint`] as
    /// deterministic pretty JSON in the same compilation pass.
    ///
    /// When [`Config::emit_rerun_if_changed`] is enabled, prints `cargo:rerun-if-changed=...`
    /// directives for the `.lower` spec, `.g4` parser/lexer files, and `.asdl` schema.
    pub fn generate(&self) -> Result<CompileOutput, CompileError> {
        let out_file = self.out_file.as_ref().ok_or_else(|| CompileError::Emit {
            message: "Config::out_file must be set before calling Config::generate".to_owned(),
        })?;
        let (source_name, src, base_dir) = self.read_spec_file()?;
        let checked = check_inner(
            &source_name,
            &src,
            &base_dir,
            self.grammar_path.as_deref(),
            self.asdl_path.as_deref(),
            &self.library_dirs,
        )?;
        let spec_file_name = self
            .spec_path
            .file_name()
            .map_or_else(|| source_name.clone(), |f| f.to_string_lossy().into_owned());
        let emit_opts = EmitOptions {
            spec_file_name,
            parser_mod: self.parser_mod.clone(),
            asdl_mod: self.asdl_mod.clone(),
        };
        let ir = build_ir(&checked.typed, &checked.schemas, &checked.projected);
        let rust_code = emit_rust(&ir, &checked.schemas, &checked.projected, &emit_opts)?;

        write_output_file(out_file, &rust_code)?;
        if let Some(footprint_file) = &self.footprint_file {
            let footprint = extract_footprint(&checked.typed, &checked.schemas);
            let json = format!("{}\n", footprint.to_json_pretty());
            write_output_file(footprint_file, &json)?;
        }

        let mut input_paths = checked.input_paths;
        self.prepend_canonical_spec(&mut input_paths);
        if self.emit_rerun_if_changed {
            for path in &input_paths {
                println!("cargo:rerun-if-changed={}", path.display());
            }
        }
        Ok(CompileOutput {
            rust_code,
            warnings: checked.warnings,
            input_paths,
        })
    }

    /// Parses and checks the specification and returns its static ASDL output footprint.
    ///
    /// When [`Config::emit_rerun_if_changed`] is enabled, prints `cargo:rerun-if-changed=...`
    /// directives for the `.lower` spec, `.g4` parser/lexer files, and `.asdl` schema.
    pub fn footprint(&self) -> Result<FootprintOutput, CompileError> {
        let (source_name, src, base_dir) = self.read_spec_file()?;
        let checked = check_inner(
            &source_name,
            &src,
            &base_dir,
            self.grammar_path.as_deref(),
            self.asdl_path.as_deref(),
            &self.library_dirs,
        )?;
        let footprint = extract_footprint(&checked.typed, &checked.schemas);
        let mut input_paths = checked.input_paths;
        self.prepend_canonical_spec(&mut input_paths);
        if self.emit_rerun_if_changed {
            for path in &input_paths {
                println!("cargo:rerun-if-changed={}", path.display());
            }
        }
        Ok(FootprintOutput {
            footprint,
            warnings: checked.warnings,
            input_paths,
        })
    }

    fn prepend_canonical_spec(&self, input_paths: &mut Vec<PathBuf>) {
        let canonical_spec =
            std::fs::canonicalize(&self.spec_path).unwrap_or_else(|_| self.spec_path.clone());
        if !input_paths.contains(&canonical_spec) {
            input_paths.insert(0, canonical_spec);
        }
    }

    fn read_spec_file(&self) -> Result<(String, String, PathBuf), CompileError> {
        let display = self.spec_path.file_name().map_or_else(
            || self.spec_path.display().to_string(),
            |f| f.to_string_lossy().into_owned(),
        );
        let src = std::fs::read_to_string(&self.spec_path).map_err(|source| {
            CompileError::Parse(ParseError::Io {
                path: self.spec_path.display().to_string(),
                source,
            })
        })?;
        let base_dir = self
            .spec_path
            .parent()
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf);
        Ok((display, src, base_dir))
    }
}

/// Compiles an in-memory `.lower` specification string against schemas resolved from `base_dir`.
pub fn compile_str(
    source_name: impl Into<String>,
    src: &str,
    base_dir: &Path,
    parser_mod: &str,
    asdl_mod: &str,
) -> Result<CompileOutput, CompileError> {
    let source_name = source_name.into();
    let emit_opts = EmitOptions {
        spec_file_name: source_name.clone(),
        parser_mod: parser_mod.to_owned(),
        asdl_mod: asdl_mod.to_owned(),
    };
    compile_str_inner(
        &source_name,
        src,
        base_dir,
        None,
        None,
        &[],
        Some(&emit_opts),
    )
}

/// Checks an in-memory `.lower` specification string without emitting Rust code.
pub fn check_str(
    source_name: impl Into<String>,
    src: &str,
    base_dir: &Path,
) -> Result<CheckOutput, CompileError> {
    let source_name = source_name.into();
    let out = compile_str_inner(&source_name, src, base_dir, None, None, &[], None)?;
    Ok(CheckOutput {
        warnings: out.warnings,
        input_paths: out.input_paths,
    })
}

/// Extracts the static ASDL output footprint of an in-memory `.lower` specification.
pub fn footprint_str(
    source_name: impl Into<String>,
    src: &str,
    base_dir: &Path,
) -> Result<FootprintOutput, CompileError> {
    let source_name = source_name.into();
    let checked = check_inner(&source_name, src, base_dir, None, None, &[])?;
    let footprint = extract_footprint(&checked.typed, &checked.schemas);
    Ok(FootprintOutput {
        footprint,
        warnings: checked.warnings,
        input_paths: checked.input_paths,
    })
}

fn write_output_file(path: &Path, contents: &str) -> Result<(), CompileError> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).map_err(|source| CompileError::Io {
            path: parent.display().to_string(),
            source,
        })?;
    }
    std::fs::write(path, contents).map_err(|source| CompileError::Io {
        path: path.display().to_string(),
        source,
    })
}

struct CheckedSpec {
    typed: sema::types::TypedSpec,
    schemas: SchemaEnv,
    projected: ProjectedCst,
    warnings: Vec<CompilerDiagnostic>,
    input_paths: Vec<PathBuf>,
}

fn check_inner(
    source_name: &str,
    src: &str,
    base_dir: &Path,
    grammar_override: Option<&Path>,
    asdl_override: Option<&Path>,
    library_dirs: &[PathBuf],
) -> Result<CheckedSpec, CompileError> {
    let spec = frontend::parse_str(source_name, src)?;
    let schemas = SchemaEnv::load_for_spec(
        &spec,
        base_dir,
        grammar_override,
        asdl_override,
        library_dirs,
    )?;
    let projected = ProjectedCst::compile(&schemas.grammar);

    let named_src = Arc::new(NamedSource::new(source_name, src.to_owned()));
    let mut diags = DiagCollector::new(named_src);

    let typed = sema::check(&spec, &schemas, &projected, &mut diags);
    exhaustiveness::check(&typed, &schemas, &projected, &mut diags);

    let (errors, warnings) = diags.into_parts();
    if !errors.is_empty() {
        return Err(CompileError::Check {
            source_name: source_name.to_owned(),
            diagnostics: errors,
        });
    }
    let input_paths = schemas.input_paths();
    Ok(CheckedSpec {
        typed,
        schemas,
        projected,
        warnings,
        input_paths,
    })
}

fn compile_str_inner(
    source_name: &str,
    src: &str,
    base_dir: &Path,
    grammar_override: Option<&Path>,
    asdl_override: Option<&Path>,
    library_dirs: &[PathBuf],
    emit_opts: Option<&EmitOptions>,
) -> Result<CompileOutput, CompileError> {
    let checked = check_inner(
        source_name,
        src,
        base_dir,
        grammar_override,
        asdl_override,
        library_dirs,
    )?;
    let rust_code = if let Some(opts) = emit_opts {
        let ir = build_ir(&checked.typed, &checked.schemas, &checked.projected);
        emit_rust(&ir, &checked.schemas, &checked.projected, opts)?
    } else {
        String::new()
    };
    Ok(CompileOutput {
        rust_code,
        warnings: checked.warnings,
        input_paths: checked.input_paths,
    })
}
