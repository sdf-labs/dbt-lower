//! Multi-file diagnostic types rendered with `miette`.

use std::sync::Arc;

use miette::{Diagnostic, NamedSource, SourceSpan};
use thiserror::Error;

use crate::ast::Span;

/// Converts an AST [`Span`] into a [`miette::SourceSpan`].
#[must_use]
pub fn to_miette_span(span: Span) -> SourceSpan {
    let start = span.start.max(0) as usize;
    let end = (span.end.max(0) as usize).max(start);
    SourceSpan::new(start.into(), end - start)
}

/// One syntax or literal-decoding diagnostic located in a `.lower` source file.
#[derive(Debug, Error, Diagnostic)]
#[error("{message}")]
pub struct SyntaxDiagnostic {
    /// Human-readable error message.
    pub message: String,
    /// Named source text attached to this diagnostic.
    #[source_code]
    pub src: Arc<NamedSource<String>>,
    /// Primary offending byte span.
    #[label("{label}")]
    pub span: SourceSpan,
    /// Short label rendered under the span underline.
    pub label: String,
    /// Optional fix suggestion.
    #[help]
    pub help: Option<String>,
}

/// Failure returned when parsing a `.lower` specification fails.
#[derive(Debug, Error, Diagnostic)]
pub enum ParseError {
    /// Failed to read the `.lower` file from disk.
    #[error("failed to read `{path}`: {source}")]
    Io {
        /// Path that failed to open or read.
        path: String,
        /// Underlying I/O error.
        #[source]
        source: std::io::Error,
    },
    /// One or more syntax errors occurred while parsing the `.lower` source.
    #[error("failed to parse `{source_name}` ({count} syntax {noun})", count = diagnostics.len(), noun = if diagnostics.len() == 1 { "error" } else { "errors" })]
    Syntax {
        /// Display name of the source file.
        source_name: String,
        /// Collected syntax diagnostics.
        #[related]
        diagnostics: Vec<SyntaxDiagnostic>,
    },
}
