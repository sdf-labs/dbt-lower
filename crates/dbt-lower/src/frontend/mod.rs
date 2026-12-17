//! `.lower` DSL frontend: generated `Lowering` parser and Stage-0 CST-to-AST visitor.

mod visitor;

use std::cell::RefCell;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;

use dbt_antlr_runtime::common_token_stream::CommonTokenStream;
use dbt_antlr_runtime::error_listener::ErrorListener;
use dbt_antlr_runtime::errors::ANTLRError;
use dbt_antlr_runtime::parser::Parser;
use dbt_antlr_runtime::recognizer::Recognizer;
use dbt_antlr_runtime::token::{TOKEN_EOF, Token};
use dbt_antlr_runtime::token_factory::CommonTokenFactory;
use dbt_antlr_runtime::{Arena, InputStream};
use miette::{NamedSource, SourceSpan};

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

pub(crate) fn exclusive_end_byte(src: &str, stop_byte: isize) -> usize {
    if stop_byte < 0 {
        return 0;
    }
    let stop = (stop_byte as usize).min(src.len());
    if stop >= src.len() {
        return src.len();
    }
    let ch_len = src[stop..].chars().next().map_or(0, char::len_utf8);
    (stop + ch_len).min(src.len())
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

        let mut builder = visitor::AstBuilder::new(src, Arc::clone(&named_src));
        let spec = builder.build_spec(spec_ctx);
        let extra = builder.into_diagnostics();
        if !extra.is_empty() {
            diagnostics.borrow_mut().extend(extra);
            return None;
        }
        Some(spec)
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
