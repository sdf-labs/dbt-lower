//! `serde::Serialize` emission model rendered by `templates/rust_lower.jinja`.

use serde::Serialize;

/// Top-level render context for `templates/rust_lower.jinja`.
#[derive(Clone, Debug, Serialize)]
pub struct FileContext {
    /// Source `.lower` display name for the file header comment.
    pub spec_file_name: String,
    /// Spec identifier (for example `MiniSql` -> `MiniSqlLoweringContext`).
    pub spec_name: String,
    /// Trait name (`<SpecName>LoweringContext`).
    pub trait_name: String,
    /// Rust path to the generated `dbt-antlr` parser module.
    pub parser_mod: String,
    /// Rust path to the generated `dbt-asdl` arena module.
    pub asdl_mod: String,
    /// Generated `NodeKind` enum identifier inside `parser_mod`.
    pub node_kind_enum: String,
    /// Whether any rule or `extern fn` is fallible.
    pub any_fallible: bool,
    /// Whether the target ASDL schema defines `span`.
    pub has_span_type: bool,
    /// Whether any rule needs the `__bind_u64` two-pass lookahead helper.
    pub needs_u64_helper: bool,
    /// Trait methods for `extern fn` declarations.
    pub extern_fns: Vec<TraitMethodModel>,
    /// Trait methods for `extern rule` declarations.
    pub extern_rules: Vec<TraitMethodModel>,
    /// Emitted module-private helper functions for local `fn` declarations.
    pub local_fns: Vec<LocalFnModel>,
    /// Emitted lowering functions for all rules.
    pub rule_fns: Vec<RuleFnModel>,
}

/// One method signature inside `<Name>LoweringContext<'i, 'a>`.
#[derive(Clone, Debug, Serialize)]
pub struct TraitMethodModel {
    /// Rust method name.
    pub name: String,
    /// Whether this method declares `<'p> ... where 'i: 'p`.
    pub has_parse_lifetime: bool,
    /// Rendered parameter list (excluding `&self`).
    pub params: String,
    /// Rendered Rust return type.
    pub ret_ty: String,
}

/// One emitted module-private `fn __fn_<name>(...)` helper function.
#[derive(Clone, Debug, Serialize)]
pub struct LocalFnModel {
    /// Emitted Rust function name (for example `__fn_helper`).
    pub fn_name: String,
    /// Authored `.lower` function name (for doc comment).
    pub source_name: String,
    /// Extra parameters rendered as `, name: Ty, ...` (or empty string).
    pub extra_params: String,
    /// Rendered Rust return type (wrapped in `Result<_, C::Error>` when fallible).
    pub ret_ty: String,
    /// Rendered Rust function body.
    pub body: String,
}

/// One emitted `pub fn lower_<rule>(...)` function.
#[derive(Clone, Debug, Serialize)]
pub struct RuleFnModel {
    /// Emitted Rust function name.
    pub fn_name: String,
    /// Grammar rule name (for doc comment).
    pub grammar_rule_name: String,
    /// Rust `<Rule>ContextAll` type name inside `__parser`.
    pub ctx_all_type: String,
    /// Extra inherited parameters rendered as `, name: Ty, ...` (or empty string).
    pub extra_params: String,
    /// Rendered Rust return type (wrapped in `Result<_, C::Error>` when fallible).
    pub ret_ty: String,
    /// Rendered Rust function body.
    pub body: String,
}
