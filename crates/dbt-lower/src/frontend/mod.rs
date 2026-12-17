//! `.lower` DSL frontend: generated `Lowering` parser and self-hosted `lowering.lower` pass.

#[allow(
    dead_code,
    unused_imports,
    unused_qualifications,
    missing_debug_implementations,
    clippy::all,
    clippy::pedantic
)]
#[rustfmt::skip]
mod lowering_lower_gen;
use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;

use bumpalo::Bump;
use dbt_antlr_runtime::common_token_stream::CommonTokenStream;
use dbt_antlr_runtime::error_listener::ErrorListener;
use dbt_antlr_runtime::errors::ANTLRError;
use dbt_antlr_runtime::parser::Parser;
use dbt_antlr_runtime::parser_rule_context::ParserRuleContext;
use dbt_antlr_runtime::recognizer::Recognizer;
use dbt_antlr_runtime::token::{CommonToken, TOKEN_EOF, Token};
use dbt_antlr_runtime::token_factory::CommonTokenFactory;
use dbt_antlr_runtime::{Arena, InputStream};
use dbt_asdl::Identifier;
use miette::{NamedSource, SourceSpan};

use crate::ast::Span;
use crate::ast::owned::Spec;
use crate::diag::{ParseError, SyntaxDiagnostic};

#[allow(
    non_snake_case,
    non_camel_case_types,
    non_upper_case_globals,
    missing_debug_implementations,
    unused_braces,
    unused_parens,
    unused_qualifications,
    dead_code,
    clippy::all,
    clippy::too_many_lines,
    clippy::str_to_string
)]
pub(crate) mod parser_gen {
    pub mod loweringlexer {
        include!(concat!(
            env!("OUT_DIR"),
            "/lowering_parser/loweringlexer.rs"
        ));
    }
    pub mod loweringlistener {
        include!(concat!(
            env!("OUT_DIR"),
            "/lowering_parser/loweringlistener.rs"
        ));
    }
    pub mod loweringparser {
        include!(concat!(
            env!("OUT_DIR"),
            "/lowering_parser/loweringparser.rs"
        ));
    }
}

struct CollectingErrorListener {
    named_src: Arc<NamedSource<String>>,
    diagnostics: Rc<RefCell<Vec<SyntaxDiagnostic>>>,
}

impl<'input, 'arena, R, Tok> ErrorListener<'input, 'arena, R, Tok> for CollectingErrorListener
where
    'input: 'arena,
    R: Recognizer<'input, 'arena, Tok> + ?Sized,
    Tok: Token + 'input,
{
    fn syntax_error(
        &self,
        _recognizer: &R,
        offending_symbol: Option<&dyn Token>,
        line: u32,
        column: i32,
        msg: &str,
        _error: Option<&ANTLRError>,
    ) {
        let input = self.named_src.inner().as_str();
        let span = match offending_symbol {
            Some(tok) if tok.get_token_type() != TOKEN_EOF && tok.get_start_index() >= 0 => {
                byte_span_for_range(input, tok.get_start_index(), tok.get_stop_index())
            }
            _ => byte_span_for_line_col(input, line, column),
        };
        self.diagnostics.borrow_mut().push(SyntaxDiagnostic {
            message: format!("syntax error: {msg}"),
            src: Arc::clone(&self.named_src),
            span,
            label: msg.to_owned(),
            help: None,
        });
    }
}

use dbt_lower_runtime::exclusive_end_byte;

struct LoweringCtx<'s, 'a> {
    src: &'s str,
    named_src: Arc<NamedSource<String>>,
    bump: &'a Bump,
    diagnostics: RefCell<Vec<SyntaxDiagnostic>>,
}

impl<'s, 'a> LoweringCtx<'s, 'a> {
    fn new(src: &'s str, named_src: Arc<NamedSource<String>>, bump: &'a Bump) -> Self {
        Self {
            src,
            named_src,
            bump,
            diagnostics: RefCell::new(Vec::new()),
        }
    }

    fn into_diagnostics(self) -> Vec<SyntaxDiagnostic> {
        self.diagnostics.into_inner()
    }

    fn push_error(&self, span: Span, message: impl Into<String>, label: impl Into<String>) {
        let start = span.start.max(0) as usize;
        let end = (span.end.max(0) as usize).max(start);
        self.diagnostics.borrow_mut().push(SyntaxDiagnostic {
            message: message.into(),
            src: Arc::clone(&self.named_src),
            span: SourceSpan::new(start.into(), end - start),
            label: label.into(),
            help: None,
        });
    }
}

impl<'i, 'a> lowering_lower_gen::LoweringLoweringContext<'i, 'a> for LoweringCtx<'_, 'a> {
    fn bump(&self) -> &'a Bump {
        self.bump
    }

    fn span_of<'p>(&self, node: &'p dyn ParserRuleContext<'i, 'p>) -> Span
    where
        'i: 'p,
    {
        let (start, end) = dbt_lower_runtime::node_byte_span_utf8(self.src, node);
        Span { start, end }
    }

    fn token_span(&self, tok: &CommonToken<'i>) -> Span {
        let (start, end) = dbt_lower_runtime::token_byte_span_utf8(self.src, tok);
        Span { start, end }
    }

    fn token_ident<'p>(&self, tok: &'p CommonToken<'i>) -> Identifier
    where
        'i: 'p,
    {
        Identifier::from(tok.get_text())
    }

    fn decode_string<'p>(&self, tok: &'p CommonToken<'i>) -> &'a str
    where
        'i: 'p,
    {
        let raw = tok.get_text();
        let span = self.token_span(tok);
        let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            self.push_error(span, "malformed string literal", "expected quoted string");
            return self.bump.alloc_str(raw);
        };
        if !inner.contains('\\') {
            return self.bump.alloc_str(inner);
        }
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch != '\\' {
                out.push(ch);
                continue;
            }
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('0') => out.push('\0'),
                Some(other) => {
                    self.push_error(
                        span,
                        format!("invalid escape sequence `\\{other}` in string literal"),
                        format!("unknown escape `\\{other}`"),
                    );
                }
                None => {
                    self.push_error(
                        span,
                        "unterminated escape sequence in string literal",
                        "trailing backslash",
                    );
                }
            }
        }
        self.bump.alloc_str(&out)
    }

    fn parse_i64<'p>(&self, tok: &'p CommonToken<'i>) -> i64
    where
        'i: 'p,
    {
        let text = tok.get_text();
        match text.parse::<i64>() {
            Ok(v) => v,
            Err(_) => {
                self.push_error(
                    self.token_span(tok),
                    format!("integer literal `{text}` overflows signed 64-bit integer"),
                    "integer out of range",
                );
                0
            }
        }
    }

    fn parse_tuple_index<'p>(&self, tok: &'p CommonToken<'i>) -> i32
    where
        'i: 'p,
    {
        let raw = self.parse_i64(tok);
        i32::try_from(raw).unwrap_or_else(|_| {
            self.push_error(
                self.token_span(tok),
                format!("tuple index `{raw}` overflows 32-bit integer"),
                "index out of range",
            );
            0
        })
    }
}

fn byte_span_for_range(src: &str, start_byte: isize, stop_byte: isize) -> SourceSpan {
    let start = (start_byte.max(0) as usize).min(src.len());
    let end = exclusive_end_byte(src, stop_byte).max(start);
    let len = (end - start).max(usize::from(start < src.len()));
    SourceSpan::new(start.into(), len)
}

fn byte_span_for_line_col(src: &str, line: u32, column: i32) -> SourceSpan {
    let target_line = line.saturating_sub(1) as usize;
    let target_col = column.max(0) as usize;
    let mut offset = 0usize;
    for (idx, line_str) in src.split_inclusive('\n').enumerate() {
        if idx == target_line {
            let col_bytes: usize = line_str.chars().take(target_col).map(char::len_utf8).sum();
            let pos = (offset + col_bytes).min(src.len());
            let len = src[pos..].chars().next().map_or(0, char::len_utf8);
            return SourceSpan::new(pos.into(), len);
        }
        offset += line_str.len();
    }
    SourceSpan::new(src.len().into(), 0)
}

/// Parses a `.lower` specification from source text.
///
/// `source_name` is displayed in `miette` diagnostics (pass a relative path for
/// deterministic diagnostics and snapshot baselines).
pub fn parse_str(source_name: impl Into<String>, src: &str) -> Result<Spec, ParseError> {
    let source_name = source_name.into();
    let named_src = Arc::new(NamedSource::new(source_name.clone(), src.to_owned()));
    let diagnostics = Rc::new(RefCell::new(Vec::<SyntaxDiagnostic>::new()));

    let result = Arena::with(|arena| {
        let mut lexer = parser_gen::loweringlexer::LoweringLexer::<_, CommonTokenFactory>::new(
            arena,
            InputStream::new(src),
        );
        lexer.remove_error_listeners();
        lexer.add_error_listener(Box::new(CollectingErrorListener {
            named_src: Arc::clone(&named_src),
            diagnostics: Rc::clone(&diagnostics),
        }));

        let tokens = CommonTokenStream::new(lexer);
        let mut parser = parser_gen::loweringparser::LoweringParser::new(arena, tokens);
        parser.remove_error_listeners();
        parser.add_error_listener(Box::new(CollectingErrorListener {
            named_src: Arc::clone(&named_src),
            diagnostics: Rc::clone(&diagnostics),
        }));
        let root_res = parser.spec();
        if !diagnostics.borrow().is_empty() {
            return None;
        }
        let Ok(spec_ctx) = root_res else {
            diagnostics.borrow_mut().push(SyntaxDiagnostic {
                message: "unexpected parser failure".to_owned(),
                src: Arc::clone(&named_src),
                span: SourceSpan::new(0.into(), 0),
                label: "parse aborted".to_owned(),
                help: None,
            });
            return None;
        };

        let bump = Bump::new();
        let ctx = LoweringCtx::new(src, Arc::clone(&named_src), &bump);
        let spec_ref = lowering_lower_gen::lower_spec(&ctx, spec_ctx);
        let extra = ctx.into_diagnostics();
        if !extra.is_empty() {
            diagnostics.borrow_mut().extend(extra);
            return None;
        }
        Some(spec_ref.to_owned())
    });

    let diags = diagnostics.take();
    match result {
        Some(spec) if diags.is_empty() => Ok(spec),
        _ => Err(ParseError::Syntax {
            source_name,
            diagnostics: diags,
        }),
    }
}

/// Reads and parses a `.lower` specification file from disk.
pub fn parse_file(path: impl AsRef<Path>) -> Result<Spec, ParseError> {
    let path = path.as_ref();
    let src = std::fs::read_to_string(path).map_err(|source| ParseError::Io {
        path: path.display().to_string(),
        source,
    })?;
    parse_str(path.display().to_string(), &src)
}
