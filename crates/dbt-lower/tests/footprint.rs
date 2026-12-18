use std::path::Path;

fn mini_sql_dir() -> &'static Path {
    Path::new("tests/fixtures/mini_sql")
}

#[test]
fn footprint_mini_sql_snapshot() {
    let footprint = dbt_lower::Config::new("tests/fixtures/mini_sql/mini_sql.lower")
        .footprint()
        .expect("mini_sql footprint");
    insta::assert_snapshot!("footprint_mini_sql", footprint.to_json_pretty());
}

#[test]
fn footprint_snowflake_sketch_snapshot() {
    let footprint =
        dbt_lower::Config::new("tests/fixtures/snowflake_footprint/snowflake_sketch.lower")
            .footprint()
            .expect("snowflake sketch footprint");
    insta::assert_snapshot!("footprint_snowflake_sketch", footprint.to_json_pretty());
}

#[test]
fn produces_narrows_recursive_extern_fn() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;

    #[produces(BinaryOp)]
    extern fn make_expr(tok: token) -> Result<expr>;

    default rule id_ -> identifier {
        tok @ _ => unquote_ident(tok),
    }

    entry rule id_ -> expr {
        tok @ _ => make_expr(tok),
    }
}
"#;
    let footprint =
        dbt_lower::footprint_str("produces_fn.lower", src, mini_sql_dir()).expect("footprint");
    assert!(!footprint.contains_product("span"));
    assert!(!footprint.contains_product("object_name"));
    assert!(footprint.contains_variant("expr", "BinaryOp"));
    assert!(!footprint.contains_variant("expr", "Ident"));
    assert!(!footprint.contains_variant("expr", "Cast"));
    assert!(footprint.contains_variant("bin_op", "Eq"));
    assert!(footprint.contains_variant("bin_op", "Add"));
    let fields = footprint
        .populated_variant_fields("expr", "BinaryOp")
        .expect("BinaryOp fields");
    let names: Vec<&str> = fields.iter().map(String::as_str).collect();
    assert_eq!(names, ["left", "op", "right"]);
}

#[test]
fn produces_narrows_extern_rule() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(Ident, IntLit)]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let footprint =
        dbt_lower::footprint_str("produces_rule.lower", src, mini_sql_dir()).expect("footprint");
    assert!(footprint.contains_variant("expr", "Ident"));
    assert!(footprint.contains_variant("expr", "IntLit"));
    assert!(!footprint.contains_variant("expr", "BinaryOp"));
    assert!(!footprint.contains_variant("expr", "Subquery"));
}

fn check_err(src: &str) -> Vec<dbt_lower::CompilerDiagnostic> {
    match dbt_lower::check_str("produces_err.lower", src, mini_sql_dir()) {
        Ok(_) => panic!("expected check failure"),
        Err(dbt_lower::CompileError::Check { diagnostics, .. }) => diagnostics,
        Err(other) => panic!("expected check error, got {other:?}"),
    }
}

#[test]
fn produces_rejects_unknown_constructor() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(NoSuchCtor)]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143" && d.message.contains("unknown constructor")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_product_return_type() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(ObjectName)]
    entry extern rule object_name(c) -> object_name;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143" && d.message.contains("product type")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_multiple_asdl_return_types() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(Eq)]
    extern fn pair() -> (expr, bin_op);
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics.iter().any(|d| {
            d.code == "dbt_lower::E143" && d.message.contains("single ASDL return type")
        }),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_non_asdl_return_type() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(Ident)]
    extern fn make_ident() -> identifier;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143"
                && d.message.contains("requires an ASDL return type")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}
