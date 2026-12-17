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

/// Secondary diagnostic span pointing into a `.g4` grammar, `.asdl` schema, or another `.lower` location.
#[derive(Debug, Error, Diagnostic)]
#[error("{message}")]
#[diagnostic(severity(Advice))]
pub struct RelatedSpan {
    /// Explanation of why this secondary location is relevant.
    pub message: String,
    /// Named source text containing the secondary span.
    #[source_code]
    pub src: Arc<NamedSource<String>>,
    /// Secondary byte span.
    #[label("{label}")]
    pub span: SourceSpan,
    /// Short label rendered under the span underline.
    pub label: String,
}

/// One semantic, projection, or exhaustiveness diagnostic produced during compilation.
#[derive(Debug, Error)]
#[error("{message}")]
pub struct CompilerDiagnostic {
    /// Diagnostic code (for example `dbt_lower::E001`).
    pub code: &'static str,
    /// Error or warning severity.
    pub severity: miette::Severity,
    /// Human-readable diagnostic summary.
    pub message: String,
    /// Named source text for the primary span.
    pub src: Arc<NamedSource<String>>,
    /// Primary offending byte span in the `.lower` file.
    pub span: SourceSpan,
    /// Short label rendered under the primary span underline.
    pub label: String,
    /// Optional fix suggestion.
    pub help: Option<String>,
    /// Optional secondary spans (for example in `.g4` or `.asdl` files).
    pub related: Vec<RelatedSpan>,
}

impl Diagnostic for CompilerDiagnostic {
    fn code<'a>(&'a self) -> Option<Box<dyn std::fmt::Display + 'a>> {
        Some(Box::new(self.code))
    }

    fn severity(&self) -> Option<miette::Severity> {
        Some(self.severity)
    }

    fn help<'a>(&'a self) -> Option<Box<dyn std::fmt::Display + 'a>> {
        self.help
            .as_deref()
            .map(|h| Box::new(h) as Box<dyn std::fmt::Display + 'a>)
    }

    fn source_code(&self) -> Option<&dyn miette::SourceCode> {
        Some(&self.src)
    }

    fn labels(&self) -> Option<Box<dyn Iterator<Item = miette::LabeledSpan> + '_>> {
        Some(Box::new(std::iter::once(miette::LabeledSpan::at(
            self.span,
            self.label.clone(),
        ))))
    }

    fn related<'a>(&'a self) -> Option<Box<dyn Iterator<Item = &'a dyn Diagnostic> + 'a>> {
        if self.related.is_empty() {
            None
        } else {
            Some(Box::new(self.related.iter().map(|r| r as &dyn Diagnostic)))
        }
    }
}

/// Top-level error returned when compiling a `.lower` specification fails.
#[derive(Debug, Error, Diagnostic)]
pub enum CompileError {
    /// Failed to parse the `.lower` specification.
    #[error(transparent)]
    #[diagnostic(transparent)]
    Parse(#[from] ParseError),

    /// Failed to load or validate the `.g4` grammar or `.asdl` schema.
    #[error("{message}")]
    Schema {
        /// Human-readable schema load error.
        message: String,
        /// Optional fix hint.
        #[help]
        help: Option<String>,
    },

    /// One or more semantic or exhaustiveness errors occurred.
    #[error(
        "failed to check `{source_name}` ({count} {noun})",
        count = diagnostics.len(),
        noun = if diagnostics.len() == 1 { "error" } else { "errors" }
    )]
    Check {
        /// Display name of the `.lower` source file.
        source_name: String,
        /// Collected error diagnostics.
        #[related]
        diagnostics: Vec<CompilerDiagnostic>,
    },

    /// Code generation failed.
    #[error("code generation failed: {message}")]
    Emit {
        /// Human-readable emission error.
        message: String,
    },

    /// Filesystem I/O failure.
    #[error("failed to access `{path}`: {source}")]
    Io {
        /// Path that failed.
        path: String,
        /// Underlying I/O error.
        #[source]
        source: std::io::Error,
    },
}

/// Accumulator for errors and warnings emitted across compiler passes.
#[derive(Debug)]
pub struct DiagCollector {
    src: Arc<NamedSource<String>>,
    errors: Vec<CompilerDiagnostic>,
    warnings: Vec<CompilerDiagnostic>,
}

impl DiagCollector {
    /// Creates a new collector bound to a `.lower` source buffer.
    #[must_use]
    pub fn new(src: Arc<NamedSource<String>>) -> Self {
        Self {
            src,
            errors: Vec::new(),
            warnings: Vec::new(),
        }
    }

    /// Returns the shared `.lower` named source.
    #[must_use]
    pub fn source(&self) -> &Arc<NamedSource<String>> {
        &self.src
    }

    /// Records an error diagnostic.
    pub fn error(
        &mut self,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> &mut CompilerDiagnostic {
        self.errors.push(CompilerDiagnostic {
            code,
            severity: miette::Severity::Error,
            message: message.into(),
            src: Arc::clone(&self.src),
            span: to_miette_span(span),
            label: label.into(),
            help: None,
            related: Vec::new(),
        });
        self.errors.last_mut().expect("just pushed")
    }

    /// Records a warning diagnostic.
    pub fn warn(
        &mut self,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
        label: impl Into<String>,
    ) -> &mut CompilerDiagnostic {
        self.warnings.push(CompilerDiagnostic {
            code,
            severity: miette::Severity::Warning,
            message: message.into(),
            src: Arc::clone(&self.src),
            span: to_miette_span(span),
            label: label.into(),
            help: None,
            related: Vec::new(),
        });
        self.warnings.last_mut().expect("just pushed")
    }

    /// Returns `true` when at least one error was recorded.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        !self.errors.is_empty()
    }

    /// Splits the collector into `(errors, warnings)`.
    #[must_use]
    pub fn into_parts(self) -> (Vec<CompilerDiagnostic>, Vec<CompilerDiagnostic>) {
        (self.errors, self.warnings)
    }
}

impl CompilerDiagnostic {
    /// Attaches a help hint to this diagnostic.
    pub fn with_help(&mut self, help: impl Into<String>) -> &mut Self {
        self.help = Some(help.into());
        self
    }

    /// Attaches a related secondary span to this diagnostic.
    pub fn with_related(&mut self, related: RelatedSpan) -> &mut Self {
        self.related.push(related);
        self
    }
}
