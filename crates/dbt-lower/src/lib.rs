//! Declarative `.g4` CST to `.asdl` AST lowering compiler.

pub mod ast;
pub mod diag;
pub mod frontend;

pub(crate) use ast::{arena, gen_views, owned, shared};

pub use diag::{ParseError, SyntaxDiagnostic};
pub use frontend::{parse_file, parse_str};
