use std::path::Path;

use miette::{Diagnostic, GraphicalReportHandler, GraphicalTheme, Report};

fn render_diag<D: Diagnostic + Send + Sync + 'static>(diag: D) -> String {
    let mut out = String::new();
    let handler =
        GraphicalReportHandler::new_themed(GraphicalTheme::unicode_nocolor()).with_width(80);
    handler
        .render_report(&mut out, Report::new(diag).as_ref())
        .expect("render miette report");
    out
}

fn mini_sql_dir() -> &'static Path {
    Path::new("tests/fixtures/mini_sql")
}

#[test]
fn footprint_mini_sql_snapshot() {
    let out = dbt_lower::Config::new("tests/fixtures/mini_sql/mini_sql.lower")
        .footprint()
        .expect("mini_sql footprint");
    assert!(out.warnings.is_empty());
    assert!(
        out.input_paths
            .iter()
            .any(|p| p.ends_with("mini_sql.lower"))
    );
    assert!(out.input_paths.iter().any(|p| p.ends_with("mini_sql.asdl")));
    let pretty = out.footprint.to_json_pretty();
    let roundtrip = dbt_lower::AsdlFootprint::from_json(&pretty).expect("roundtrip pretty JSON");
    assert_eq!(roundtrip, out.footprint);
    let compact = out.footprint.to_json();
    let roundtrip_compact =
        dbt_lower::AsdlFootprint::from_json(&compact).expect("roundtrip compact JSON");
    assert_eq!(roundtrip_compact, out.footprint);
    insta::assert_snapshot!("footprint_mini_sql", pretty);
}

#[test]
fn footprint_snowflake_sketch_snapshot() {
    let out = dbt_lower::Config::new("tests/fixtures/snowflake_footprint/snowflake_sketch.lower")
        .footprint()
        .expect("snowflake sketch footprint");
    assert!(out.warnings.is_empty());
    let pretty = out.footprint.to_json_pretty();
    let roundtrip = dbt_lower::AsdlFootprint::from_json(&pretty).expect("roundtrip pretty JSON");
    assert_eq!(roundtrip, out.footprint);
    insta::assert_snapshot!("footprint_snowflake_sketch", pretty);
}

#[test]
fn produces_is_shallow_without_child_recursion() {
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
    let out =
        dbt_lower::footprint_str("produces_shallow.lower", src, mini_sql_dir()).expect("footprint");
    let fp = &out.footprint;
    assert!(!fp.contains_product("span"));
    assert!(!fp.contains_product("object_name"));
    assert!(fp.contains_variant("expr", "BinaryOp"));
    assert!(!fp.contains_variant("expr", "Ident"));
    assert!(!fp.contains_variant("bin_op", "Eq"));
    assert!(!fp.contains_variant("bin_op", "Add"));
    let fields = fp
        .populated_variant_fields("expr", "BinaryOp")
        .expect("BinaryOp fields");
    let names: Vec<&str> = fields.iter().map(String::as_str).collect();
    assert_eq!(names, ["left", "op", "right"]);
}

#[test]
fn unannotated_extern_remains_fully_conservative() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry extern rule stmt(c) -> stmt;
}
"#;
    let out =
        dbt_lower::footprint_str("conservative.lower", src, mini_sql_dir()).expect("footprint");
    let fp = &out.footprint;
    assert!(fp.contains_variant("stmt", "QueryStmt"));
    assert!(fp.contains_variant("stmt", "CreateTable"));
    assert!(fp.contains_variant("query_body", "Select"));
    assert!(fp.contains_variant("expr", "BinaryOp"));
    assert!(fp.contains_variant("bin_op", "Eq"));
    assert!(fp.contains_product("column_def"));
}

#[test]
fn produces_multi_type_and_field_precise() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(
        stmt::CreateTable(name, columns),
        column_def(name, data_type),
        expr::BinaryOp(left, op),
        bin_op::Eq,
    )]
    entry extern rule stmt(c) -> stmt;
}
"#;
    let out =
        dbt_lower::footprint_str("produces_multi.lower", src, mini_sql_dir()).expect("footprint");
    let fp = &out.footprint;
    assert!(fp.contains_variant("stmt", "CreateTable"));
    assert!(!fp.contains_variant("stmt", "DropTable"));
    assert!(fp.contains_product("column_def"));
    assert!(!fp.contains_product("table_constraint"));
    assert!(fp.contains_variant("expr", "BinaryOp"));
    assert!(fp.contains_variant("bin_op", "Eq"));
    assert!(!fp.contains_variant("bin_op", "Add"));

    let create_fields: Vec<&str> = fp
        .populated_variant_fields("stmt", "CreateTable")
        .expect("CreateTable fields")
        .iter()
        .map(String::as_str)
        .collect();
    assert_eq!(create_fields, ["columns", "name"]);

    let col_fields: Vec<&str> = fp
        .populated_product_fields("column_def")
        .expect("column_def fields")
        .iter()
        .map(String::as_str)
        .collect();
    assert_eq!(col_fields, ["data_type", "name"]);

    let bin_fields: Vec<&str> = fp
        .populated_variant_fields("expr", "BinaryOp")
        .expect("BinaryOp fields")
        .iter()
        .map(String::as_str)
        .collect();
    assert_eq!(bin_fields, ["left", "op"]);
    assert!(fp.populated_variant_fields("bin_op", "Eq").is_none());
}

#[test]
fn produces_empty_field_list_and_empty_attr() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;

    #[produces(DropTable(), expr::NullLit())]
    extern fn make_drop(tok: token) -> stmt;

    #[produces()]
    extern fn validate_stmt(s: stmt) -> stmt;

    default rule id_ -> identifier {
        tok @ _ => unquote_ident(tok),
    }

    entry rule id_ -> stmt {
        tok @ _ => validate_stmt(make_drop(tok)),
    }
}
"#;
    let out = dbt_lower::footprint_str("produces_empty_fields.lower", src, mini_sql_dir())
        .expect("footprint");
    let fp = &out.footprint;
    assert!(fp.contains_variant("stmt", "DropTable"));
    assert!(fp.contains_variant("expr", "NullLit"));
    assert!(!fp.contains_variant("stmt", "CreateTable"));
    assert!(fp.populated_variant_fields("stmt", "DropTable").is_none());
    assert!(fp.populated_variant_fields("expr", "NullLit").is_none());
}

#[test]
fn produces_wildcard_fields_only_updates_inhabited_matching_variants() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;

    #[produces(expr::*(negated), expr::NullLit)]
    extern fn flip_negated(e: expr) -> expr;

    default rule id_ -> identifier {
        tok @ _ => unquote_ident(tok),
    }

    entry rule id_ -> expr {
        tok @ _ => {
            let ident = Ident { name: unquote_ident(tok) };
            let is_null = IsNull { e: ident, negated: false };
            flip_negated(is_null)
        },
    }
}
"#;
    let out = dbt_lower::footprint_str("produces_wildcard.lower", src, mini_sql_dir())
        .expect("footprint");
    let fp = &out.footprint;

    assert!(fp.contains_variant("expr", "Ident"));
    assert!(fp.contains_variant("expr", "IsNull"));
    assert!(fp.contains_variant("expr", "NullLit"));
    assert!(!fp.contains_variant("expr", "Between"));

    let ident_fields: Vec<&str> = fp
        .populated_variant_fields("expr", "Ident")
        .expect("Ident fields")
        .iter()
        .map(String::as_str)
        .collect();
    assert_eq!(ident_fields, ["name"]);

    let is_null_fields: Vec<&str> = fp
        .populated_variant_fields("expr", "IsNull")
        .expect("IsNull fields")
        .iter()
        .map(String::as_str)
        .collect();
    assert_eq!(is_null_fields, ["e", "negated"]);
    assert!(fp.populated_variant_fields("expr", "NullLit").is_none());
}

#[test]
fn produces_allows_product_and_tuple_return_types() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(object_name(path))]
    entry extern rule object_name(c) -> object_name;

    #[produces(Ident(name), Eq)]
    extern fn pair() -> (expr, bin_op);

    entry rule id_ -> (expr, bin_op) {
        _ => pair(),
    }
}
"#;
    let out = dbt_lower::footprint_str("produces_product_tuple.lower", src, mini_sql_dir())
        .expect("footprint");
    let fp = &out.footprint;
    assert!(fp.contains_product("object_name"));
    assert!(fp.contains_variant("expr", "Ident"));
    assert!(fp.contains_variant("bin_op", "Eq"));
    assert!(!fp.contains_variant("bin_op", "Add"));
    let obj_fields: Vec<&str> = fp
        .populated_product_fields("object_name")
        .expect("object_name fields")
        .iter()
        .map(String::as_str)
        .collect();
    assert_eq!(obj_fields, ["path"]);
}

#[test]
fn produces_narrows_extern_rule() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(Ident, IntLit)]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let out =
        dbt_lower::footprint_str("produces_rule.lower", src, mini_sql_dir()).expect("footprint");
    let fp = &out.footprint;
    assert!(fp.contains_variant("expr", "Ident"));
    assert!(fp.contains_variant("expr", "IntLit"));
    assert!(!fp.contains_variant("expr", "BinaryOp"));
    assert!(!fp.contains_variant("expr", "Subquery"));
}

#[test]
fn config_generate_writes_footprint_file() {
    let tmp = std::env::temp_dir().join(format!(
        "dbt-lower-footprint-gen-test-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    let rs_out = tmp.join("mini_sql_lower.rs");
    let fp_out = tmp.join("nested/mini_sql.footprint.json");

    let spec = "tests/fixtures/mini_sql/mini_sql.lower";
    let gen_out = dbt_lower::Config::new(spec)
        .out_file(&rs_out)
        .footprint_file(&fp_out)
        .generate()
        .expect("generate with footprint_file");
    assert!(!gen_out.rust_code.is_empty());
    assert!(rs_out.exists());
    assert!(fp_out.exists());

    let written_json = std::fs::read_to_string(&fp_out).expect("read footprint json");
    let loaded = dbt_lower::AsdlFootprint::from_json(&written_json).expect("parse footprint json");
    let direct = dbt_lower::Config::new(spec)
        .footprint()
        .expect("direct footprint");
    assert_eq!(loaded, direct.footprint);

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn footprint_from_json_rejects_invalid_ctor_id() {
    let bad = r#"{"asdl_module":"M","inhabited_ctors":["::Bad"],"populated_fields":{}}"#;
    assert!(dbt_lower::AsdlFootprint::from_json(bad).is_err());

    let bad_key =
        r#"{"asdl_module":"M","inhabited_ctors":[],"populated_fields":{"a::b::c":["x"]}}"#;
    assert!(dbt_lower::AsdlFootprint::from_json(bad_key).is_err());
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
fn produces_rejects_unknown_qualified_type() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(no_such_type::Ident)]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143" && d.message.contains("unknown ASDL type")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_qualified_product_type() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(object_name::ObjectName)]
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
fn produces_rejects_sum_type_as_constructor() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(expr)]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143"
                && d.message.contains("sum type, not a constructor")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_unknown_field_on_ctor() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(expr::Ident(name, bogus_field))]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143"
                && d.message.contains("unknown field `bogus_field`")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_wildcard_on_product_type() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(object_name::*(path))]
    entry extern rule object_name(c) -> object_name;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143" && d.message.contains("requires an ASDL sum type")),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn produces_rejects_unknown_field_on_wildcard_sum() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(expr::*(nonexistent))]
    entry extern rule primary_expr(c) -> expr;
}
"#;
    let diagnostics = check_err(src);
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == "dbt_lower::E143"
                && d.message.contains("unknown field `nonexistent`")),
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
        diagnostics.iter().any(|d| {
            d.code == "dbt_lower::E143" && d.message.contains("requires an ASDL return type")
        }),
        "unexpected diagnostics: {diagnostics:?}"
    );
}

#[test]
fn diag_produces_unknown_field_snapshot() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(stmt::CreateTable(name, bogus_field))]
    entry extern rule stmt(c) -> stmt;
}
"#;
    let err = dbt_lower::check_str("produces_unknown_field.lower", src, mini_sql_dir())
        .expect_err("expected E143 unknown field error");
    insta::assert_snapshot!("diag_produces_unknown_field", render_diag(err));
}

#[test]
fn diag_produces_wildcard_on_product_snapshot() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    #[produces(object_name::*(path))]
    entry extern rule object_name(c) -> object_name;
}
"#;
    let err = dbt_lower::check_str("produces_wildcard_product.lower", src, mini_sql_dir())
        .expect_err("expected E143 wildcard on product error");
    insta::assert_snapshot!("diag_produces_wildcard_on_product", render_diag(err));
}
