//! Declarative `.g4` CST to `.asdl` AST lowering compiler.

pub mod ast;
pub mod config;
pub mod diag;
pub mod emit_rust;
pub mod exhaustiveness;
pub mod frontend;
pub mod ir;
pub mod projection;
pub mod schemas;
pub mod sema;

pub(crate) use ast::{arena, gen_views, owned, shared};

pub use config::{CheckOutput, CompileOutput, Config, check_str, compile_str};
pub use diag::{CompileError, CompilerDiagnostic, ParseError, RelatedSpan, SyntaxDiagnostic};
pub use frontend::{parse_file, parse_str};
