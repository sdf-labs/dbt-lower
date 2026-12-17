//! Generic lowering error carrying a message and a target-schema span.

use std::fmt;

/// Error returned by `unsupported!(...)` arms and fallible lowering hooks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LowerError<S> {
    /// Human-readable diagnostic message.
    pub message: String,
    /// Source span where lowering failed.
    pub span: S,
}

impl<S> LowerError<S> {
    /// Creates a new lowering error with `message` and `span`.
    #[must_use]
    pub fn new(message: impl Into<String>, span: S) -> Self {
        Self {
            message: message.into(),
            span,
        }
    }
}

impl<S> fmt::Display for LowerError<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl<S: fmt::Debug> std::error::Error for LowerError<S> {}
