# `dbt-lower`

`dbt-lower` is a declarative tree-lowering compiler. It compiles `.lower` specifications into Rust code that converts `dbt-antlr` Concrete Syntax Trees (CSTs) into `dbt-asdl` arena-allocated Abstract Syntax Trees (ASTs).

The compiler reads both the input ANTLR `.g4` grammar and the target Zephyr `.asdl` schema. It checks type safety and two-level grammar exhaustiveness at compile time, then generates zero-copy Rust code over `ctx.children_slice()`.

---

## Workspace Layout

The workspace contains three crates:

| Crate | Role |
|---|---|
| `crates/dbt-lower` | Build-time compiler library, `build.rs` driver (`dbt_lower::Config`), and `dbt-lower` CLI. |
| `crates/dbt-lower-runtime` | Lightweight runtime dependency for generated lowering code (`bumpalo`, `dbt-antlr-runtime`, and `dbt-asdl` core). |
| `crates/mini-sql-witness` | End-to-end test crate that compiles a split `.g4` parser, an `.asdl` schema, and a `.lower` specification. |

`crates/dbt-lower` is self-hosted. `crates/dbt-lower/grammars/lowering.lower` lowers `Lowering.g4` CSTs into `lowering.asdl` ASTs and compiles into `crates/dbt-lower/src/frontend/lowering_lower_gen.rs`.

If you edit `Lowering.g4`, `lowering.asdl`, or `lowering.lower`, run the regeneration script:

```sh
./crates/dbt-lower/regen_frontend.sh
```

---

## `.lower` Language Reference

### File Header

Every `.lower` file starts with a header block:

```rust
lowering MySql from "MySqlParser.g4" to Sql in "sql.asdl" {
    // declarations
}
```

- `MySql` sets the generated trait name (`MySqlLoweringContext<'i, 'a>`).
- The `from` path resolves the `.g4` parser grammar relative to the `.lower` file. Split grammars that declare `options { tokenVocab = MyLexer; }` load the lexer grammar automatically.
- The `in` path resolves the `.asdl` schema relative to the `.lower` file.

### Declarations

| Syntax | Purpose |
|---|---|
| `extern fn name(p: ty, ...) -> ret;` | Declares a Rust helper method on `<Name>LoweringContext`. |
| `fn name(p: ty, ...) -> ret = expr;` | Declares a module-private helper function. Participates in fallibility tracking. |
| `extern rule name(ctx, p: ty, ...) -> ret;` | Delegates a grammar rule to a hand-written Rust method on `<Name>LoweringContext`. |
| `#[produces(item, ...)] extern fn ...` or `extern rule ...` | Declares a shallow, field-precise static ASDL footprint for an escape hatch. |
| `unwrap rule r -> ret;` | Auto-unwraps a rule whose alternatives each contain one child subrule that lowers to `ret`. |
| `unwrap rule (r1 \| r2 \| ...) -> ret;` | Applies `unwrap rule` to a group of rules. |
| `[entry] [default] rule r[(params)] -> ret { ... }` | Defines a multi-arm lowering rule over the alternatives of `.g4` rule `r`. |
| `[entry] [default] rule (r1 \| r2) -> ret { ... }` | Applies the same rule body to a group of pure-terminal or structurally identical rules. |
| `[entry] rule r(ebnf_seq) -> ret = expr;` | Defines a single-alternative inline lowering rule. |
| `rule r -> ret = token_map { ... };` | Maps single-token alternatives to AST expressions. |

Mark entry points with `entry`. Mark the preferred implicit lowering for a rule with `default` when multiple zero-argument rules target the same type.

### Types

- **ASDL types**: any sum, product, or builtin type from the target `.asdl` file (`identifier`, `string`, `int`, `long`, `byte`, `bool`, `span`).
- **CST types**: `token` for a lexer token (`&'p CommonToken<'i>`), or `@rule_name` for an unlowered parser rule context.
- **Quantifiers**: `T?` (`Option<T>`), `T*` and `T+` (`bumpalo::collections::Vec<'a, T>` for AST elements, `Vec<T>` for CST elements).
- **Tuples**: `()`, `(T1, T2, ...)`.
- **Fallible returns**: `Result<T>` on top-level `extern fn` and `extern rule` return types only.

### EBNF Patterns (LHS)

Rule arms and CST `match` arms match `.g4` productions directly in left-to-right order.

- **Unlabeled rules**: write the sequence directly (`CREATE rep=or_replace? TABLE name=object_ref`).
- **Labeled `#alt` rules**: prefix with `#AltLabel(...)` or bare `#AltLabel`.
- **Bindings**:
  - `x=elem`: binds one value (or `Option` inside `(...)?`).
  - `xs+=elem`: collects into a list inside `(...)*` or `(...)+`.
  - `items+=(a=e1 b=e2?)*`: binds a list of per-iteration tuples.
  - `tok @ _`: binds any single unmatched token in pure-terminal keyword-union rules.
  - `_` or `_=elem`: discards a value-bearing or choice-bearing element explicitly.
  - `..`: discards the remaining suffix of an alternative.
- **Choice merging**: `(x=rule_a | x=rule_b)` or `x=(rule_a | rule_b)` merges compatible branches into one binding.
- **Multi-pattern arms**: `PAT_1 | PAT_2 => expr` shares one body across alternatives that bind identical variable names and types.

### Expressions, Coercions, and ASDL Defaults (RHS)

- **ASDL construction**: `Ctor { field: val, shorthand }` constructs an ASDL product or sum variant in the bump arena. Omitted fields receive canonical defaults: `false` for `bool`, `None` for `T?`, empty `BVec` for `T*`, and `span_of(ctx)` for `span`.
- **Record updates**: `Product { field: val, ..base }` clones unspecified fields from `base` and keeps `base.span` unless `span` is overridden. `SumType { attr: val, ..base }` updates shared `attributes` on any `CompoundSum`.
- **Field and tuple projection**: `expr.field` reads ASDL product fields and shared sum attributes. `tup.0` reads tuple slots.
- **Implicit lowering and coercions**:
  - Passing `@rule_a` to a slot of type `T` inserts the unique zero-argument lowering `rule_a -> T`.
  - Quantifiers lift automatically (`@rule_a? -> T?`, `@rule_a* -> T*`, `T -> T?`).
  - Explicit calls use `lower(x)` or `lower rule_name(x, arg = val)` for rules with inherited parameters.
- **Control flow and blocks**:
  - `{ let x = e1; let (a, b): (int, bool) = e2; tail }`
  - `if cond { a } else if cond2 { b } else { c }`
  - `match scrutinee { pat1 | pat2 => body, ... }`
  - `matches!(scrutinee, pat)`
  - Nested OR-patterns work in `match` and `matches!`: `Some("a" | "b")`, `Node { kind: A | B }`.
- **Option and list combinators**:
  - `lhs ?? rhs` unwraps `Option<T>` (right-associative). `opt.map(|x| a) ?? b` fuses into a single Rust `match` block.
  - `opt.map(|x| body)`, `opt.and_then(|x| body)`, `opt.flatten()`, `opt.is_some()`, `opt.is_none()`.
  - `map(list, |x| body)`, `flat_map(list, |x| list_body)`, `fold_left(init, list, |acc, x| body)`, `zip(a, b)`, `list.is_empty()`, `a ++ b`.
  - Closure parameters accept optional type annotations such as `|acc: row_pattern?, p|`.
- **Spans and errors**:
  - `@span` evaluates to the current rule context span. `span_of(x)` evaluates to the span of a CST node or token.
  - `unsupported!("message")` aborts lowering with `ctx.unsupported(...)`. Rules that reach `unsupported!` or a `Result<T>` `extern` become fallible automatically.

---

## Two-Level Static Exhaustiveness

`dbt-lower` enforces grammar coverage at two levels without edits to the `.g4` file:

1. **Level 1 (Rule and alternative totality)**: Starting from `entry rule` declarations, the checker traces every implicit and explicit `lower` edge. Each reachable `.g4` rule must cover every outer alternative via `rule`, `unwrap rule`, `default rule`, `token_map`, inline `match`, or an `extern rule` leaf.
2. **Level 2 (Intra-production EBNF accounting and pattern completeness)**:
   - Fixed single-token keywords and punctuation match positionally as structural literals.
   - Every subrule, value token, choice `(A | B)`, negated set `~(...)`, and optional or repeated group must appear in the arm pattern. Unconsumed elements fail compilation with `E202`.
   - Unused bindings in `let`, closures, and patterns emit `W203` unless prefixed with `_`.
   - Value and AST `match` expressions run Maranget usefulness checking. Missing cases fail with `E204` and print a counterexample witness. Unreachable arms emit `W202` (or `W201` in `token_map`).

### Contextual `match` Identifiers

A bare identifier inside a value `match` pattern resolves in fixed order:

1. `None` (when the scrutinee is `Option<T>`).
2. A lexer token constant (when the scrutinee is `token` or a token set).
3. A 0-ary ASDL constructor (when the scrutinee is an ASDL type).
4. A single-element `@rule` alternative (for CST `match`).
5. A lowercase variable binding.

Unresolved `UPPER_CASE` and `PascalCase` names fail with `E115` instead of binding a catch-all variable silently.

---

## Static ASDL Footprint

`dbt-lower` extracts the static set of ASDL constructors and fields that a `.lower` specification can produce. Use `Config::footprint`, set `Config::footprint_file` during `Config::generate`, or run the CLI command:

```sh
dbt-lower footprint spec.lower
```

`Config::footprint` returns a `FootprintOutput` with `footprint`, `warnings`, and `input_paths`. `AsdlFootprint` serializes to deterministic JSON via `to_json` and `to_json_pretty`, and deserializes via `AsdlFootprint::from_json`. It has these fields:

- `asdl_module`: target ASDL module name.
- `inhabited_ctors`: sorted set of product and sum constructor keys. A product key is `type`. A sum constructor key is `type::Ctor`.
- `populated_fields`: sorted map from constructor key to the set of fields that lowering code can set to a non-default value.

Omitted ASDL fields hold the canonical default value: `false` for `bool`, `None` for `T?`, and an empty sequence for `T*`. The analyzer does not include `span` attribute fields in `populated_fields`. It also excludes fields that every initialization sets to a literal default value.

An unannotated `extern fn` or `extern rule` marks the full transitive ASDL closure of its return type as inhabited. Add `#[produces(...)]` to replace that closure with a shallow, multi-type, field-precise contract:

```rust
#[produces(
    Varchar(nullable, precision),
    Struct(nullable, fields),
    struct_field(name, t),
    table_factor::*(alias, column_aliases),
)]
extern fn dispatch_type(tok: token) -> Result<data_type>;
```

Each item in `#[produces(...)]` uses one of three shallow forms:

- `Ctor` or `type::Ctor` (or `product_type` for a product): marks that constructor inhabited and marks all non-`span` fields populated. It does not recurse into child ASDL field types. An unqualified name resolves against the return type first and then falls back to unique schema lookup.
- `Ctor(f1, f2, ...)` or `type::Ctor(f1, f2, ...)`: marks that constructor inhabited and marks only the listed fields populated. Use `Ctor()` when every field holds its canonical default.
- `type::*(f1, f2, ...)`: marks no new constructors inhabited. It adds each listed field to every already-inhabited variant of sum `type` that declares that field.

An empty `#[produces()]` attribute marks no new constructors or fields.
---

## Runtime Contract (`dbt-lower-runtime` and `<Name>LoweringContext`)

Generated Rust files depend only on `bumpalo`, `dbt-antlr-runtime`, `dbt-asdl`, and `dbt-lower-runtime`.

### What `dbt-lower-runtime` Provides

- `bind_u64`: generic two-pass bitmask cursor matcher called by generated finite-lookahead rules (up to 64 EBNF leaves).
- `LowerError<S>`: generic `Error` struct carrying `message: String` and a schema-defined `span: S`.
- Span extractors in `dbt_lower_runtime::span`: `exclusive_end_byte`, `byte_span_indices`, `byte_span_utf8`, `start_line_col`, `end_line_col`, plus `dbt-antlr-runtime` context and token wrappers (`node_byte_span`, `token_byte_span`, `node_byte_span_utf8`, `token_byte_span_utf8`, `node_line_col_span`, `token_line_col_span`).
- Zero-heap-allocation lexical helpers in `dbt_lower_runtime::text`: `unquote_ident`, `unquote_ident_in`, `unquote_ident_lower_unquoted`, `lower_ident`, `lower_str_in`, `decode_single_quoted_string`, `decode_single_quoted_in`, `decode_dollar_or_single_quoted_in`, `canonical_number`, `canonical_number_in`, and integer parsers (`parse_i32`, `parse_i64`, `parse_opt_i32`, `parse_opt_u8`, plus `*_token` wrappers).

### Implementing `<Name>LoweringContext<'i, 'a>`

For a specification named `MiniSql`, `dbt-lower` emits `pub trait MiniSqlLoweringContext<'i, 'a>` and one `pub fn lower_<rule>` per rule. Implement the trait on a lightweight context struct that holds `&'a bumpalo::Bump`:

- `fn bump(&self) -> &'a Bump`: returns the target AST arena.
- `type Error` and `fn unsupported(...) -> Self::Error`: emitted only when at least one rule or `extern` is fallible.
- `fn span_of(...) -> Span` and `fn token_span(...) -> Span`: emitted only when the `.asdl` schema defines `span`.
- One method per `extern fn` and `extern rule` declaration.

---

## `build.rs` and CLI Integration

### `Cargo.toml`

Add `dbt-lower` as a build dependency and `dbt-lower-runtime` as a runtime dependency:

```toml
[dependencies]
bumpalo = { version = "3", features = ["collections"] }
dbt-antlr-runtime = "0.19.0"
dbt-asdl = { version = "2.1.1", default-features = false }
dbt-lower-runtime = "1.0"

[build-dependencies]
dbt-antlr-codegen = { version = "0.19.0", default-features = false, features = ["generator"] }
dbt-asdl = { version = "2.1.1", default-features = false }
dbt-lower = "1.0"
```

### `build.rs`

Use `dbt_lower::Config` to generate the lowering module into `OUT_DIR`:

```rust
use std::path::PathBuf;

fn main() {
    let manifest = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").unwrap());

    dbt_lower::Config::new(manifest.join("lowering/my_lang.lower"))
        .out_file(out_dir.join("my_lang_lower.rs"))
        .parser_mod("crate::parser_gen::mylangparser")
        .asdl_mod("crate::ast::arena")
        .emit_rerun_if_changed(true)
        .generate()
        .expect("generate lowering module");
}
```

`emit_rerun_if_changed(true)` emits `cargo:rerun-if-changed=...` lines for the `.lower` file, the `.g4` parser and `tokenVocab` lexer files, and the `.asdl` schema.

Include the generated module in your crate:

```rust
pub mod lower_gen {
    include!(concat!(env!("OUT_DIR"), "/my_lang_lower.rs"));
}
```

### CLI Commands

Run `dbt-lower` directly from the command line to inspect or check specifications:

```sh
dbt-lower parse spec.lower
dbt-lower dump-ast spec.lower
dbt-lower check spec.lower
dbt-lower footprint spec.lower
dbt-lower generate spec.lower out.rs --parser-mod crate::parser --asdl-mod crate::ast::arena --footprint-file out.footprint.json
```
