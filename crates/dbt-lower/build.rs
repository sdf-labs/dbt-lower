use std::path::PathBuf;

fn main() {
    let manifest =
        PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR").expect("OUT_DIR"));

    let asdl_path = manifest.join("schema/lowering.asdl");
    let ast_out = out_dir.join("lowering_ast.rs");
    dbt_asdl::codegen::rust::generate_trees(&asdl_path, &ast_out).unwrap_or_else(|e| {
        panic!(
            "failed to generate lowering_ast from {}: {e}",
            asdl_path.display()
        )
    });
    println!("cargo:rerun-if-changed={}", asdl_path.display());

    let grammar_path = manifest.join("grammars/Lowering.g4");
    let parser_out = out_dir.join("lowering_parser");
    std::fs::create_dir_all(&parser_out).expect("create lowering_parser output directory");
    dbt_antlr_codegen::Config::new(&grammar_path)
        .out_dir(&parser_out)
        .static_dfa_only(true)
        .quiet(true)
        .generate()
        .unwrap_or_else(|e| {
            panic!(
                "failed to generate Lowering parser from {}: {e:?}",
                grammar_path.display()
            )
        });
    println!("cargo:rerun-if-changed={}", grammar_path.display());
}
