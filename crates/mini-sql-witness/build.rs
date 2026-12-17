use std::path::PathBuf;

fn main() {
    let manifest =
        PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR"));
    let fixtures = manifest.join("../dbt-lower/tests/fixtures/mini_sql");

    let asdl_path = fixtures.join("mini_sql.asdl");
    let ast_out = out_dir.join("mini_sql_ast.rs");
    dbt_asdl::codegen::rust::generate_trees(&asdl_path, &ast_out).unwrap_or_else(|e| {
        panic!("failed to generate mini_sql_ast: {e}");
    });
    println!("cargo:rerun-if-changed={}", asdl_path.display());

    let lexer_g4 = fixtures.join("MiniSqlLexer.g4");
    let parser_g4 = fixtures.join("MiniSqlParser.g4");
    let parser_out = out_dir.join("mini_sql_parser");
    std::fs::create_dir_all(&parser_out).expect("create parser out dir");

    dbt_antlr_codegen::Config::new(&lexer_g4)
        .out_dir(&parser_out)
        .static_dfa_only(true)
        .quiet(true)
        .generate()
        .unwrap_or_else(|e| panic!("failed to generate MiniSqlLexer: {e:?}"));

    dbt_antlr_codegen::Config::new(&parser_g4)
        .out_dir(&parser_out)
        .lib_dir(&fixtures)
        .static_dfa_only(true)
        .quiet(true)
        .generate()
        .unwrap_or_else(|e| panic!("failed to generate MiniSqlParser: {e:?}"));

    let lower_spec = fixtures.join("mini_sql.lower");
    let lower_out = out_dir.join("mini_sql_lower.rs");
    dbt_lower::Config::new(&lower_spec)
        .out_file(&lower_out)
        .parser_mod("crate::parser_gen::minisqlparser")
        .asdl_mod("crate::ast::arena")
        .emit_rerun_if_changed(true)
        .generate()
        .unwrap_or_else(|e| panic!("failed to generate mini_sql_lower: {e:?}"));
}
