//! Generated AST types for the `.lower` DSL (from `schema/lowering.asdl`).

#![allow(missing_docs, dead_code, unused_imports, clippy::all)]

pub(crate) mod shared {
    include!(concat!(env!("OUT_DIR"), "/lowering_ast.rs"));
}

pub mod arena {
    include!(concat!(env!("OUT_DIR"), "/lowering_ast_arena.rs"));
}

pub mod owned {
    include!(concat!(env!("OUT_DIR"), "/lowering_ast_owned.rs"));
}

mod gen_sexpr {
    include!(concat!(env!("OUT_DIR"), "/lowering_ast_sexpr.rs"));
}

pub(crate) mod gen_views {
    include!(concat!(env!("OUT_DIR"), "/lowering_ast_views.rs"));
}

pub use gen_views::*;
pub use shared::*;
