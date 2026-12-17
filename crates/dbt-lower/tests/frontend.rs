use dbt_asdl::Sexpr;
use miette::{GraphicalReportHandler, GraphicalTheme, Report};

fn render_miette(err: dbt_lower::ParseError) -> String {
    let mut out = String::new();
    let handler =
        GraphicalReportHandler::new_themed(GraphicalTheme::unicode_nocolor()).with_width(80);
    handler
        .render_report(&mut out, Report::new(err).as_ref())
        .expect("render miette report");
    out
}

const PLAN_SNOWFLAKE_SKETCH: &str = include_str!("fixtures/snowflake_sketch.lower");

#[test]
fn parses_plan_snowflake_sketch() {
    let spec = dbt_lower::parse_str("snowflake.lower", PLAN_SNOWFLAKE_SKETCH)
        .unwrap_or_else(|e| panic!("expected sketch to parse:\n{}", render_miette(e)));
    assert_eq!(spec.name.as_str(), "Snowflake");
    assert_eq!(spec.grammar_path.as_ref(), "SnowflakeParser.g4");
    assert_eq!(spec.asdl_module.as_str(), "Sql");
    assert_eq!(spec.asdl_path.as_ref(), "sql.asdl");
    assert_eq!(spec.decls.len(), 18);
    insta::assert_snapshot!("plan_snowflake_sketch", spec.to_sexpr());
}

const ALL_CONSTRUCTS_SPEC: &str = r#"
/* Block comment covering remaining DSL features */
lowering Mini from "Mini.g4" to MiniSql in "mini.asdl" {
    extern rule custom_walk(ctx, from: identifier, to: string?) -> (stmt, constraint*);

    rule token_kind -> kind = token_map {
        A | B => Alpha,
        tok @ _ => fallback(tok),
        _ => Unknown,
    };

    rule grant_stmt -> stmt {
        (GRANT | REVOKE) ~(SEMICOLON | EOF)+ => unsupported!("grant"),
    }

    rule labeled_rule -> expr {
        #bareAlt => Lit { value: 42 },
        #withFields(from=id_ to=id_ ..) => {
            let (a, _) = (from, to);
            if !a.is_empty() && a == to || from != to {
                Pair { from, to, default: true, in: false }
            } else {
                match a {
                    #nested(x=id_) => x.trim().len(),
                    Node { match: 1, rule: "ok\n", .. } => 0,
                    Empty { .. } => [1, 2],
                    [true, false] => (),
                }
            }
        },
    }

    rule type_coverage(a: Result<string>, b: @rule_ctx+, c: (int, bool?)) -> file =
        File { items: [] };
}
"#;

#[test]
fn parses_labeled_alts_blocks_if_negation_and_contextual_keywords() {
    let spec = dbt_lower::parse_str("all_constructs.lower", ALL_CONSTRUCTS_SPEC)
        .unwrap_or_else(|e| panic!("expected spec to parse:\n{}", render_miette(e)));
    assert_eq!(spec.decls.len(), 5);
    insta::assert_snapshot!("all_constructs", spec.to_sexpr());
}

#[test]
fn preserves_exact_byte_spans_with_utf8() {
    let src =
        "lowering Demo from \"a/π.g4\" to M in \"m.asdl\" {\n    unwrap rule stmt -> stmt;\n}\n";
    let spec = dbt_lower::parse_str("utf8.lower", src).expect("utf8 spec parses");
    assert_eq!(spec.grammar_path.as_ref(), "a/π.g4");
    assert_eq!(spec.decls.len(), 1);
    let decl_span = match &spec.decls[0] {
        dbt_lower::ast::owned::Decl::UnwrapRule(u) => u.span,
        other => panic!("unexpected decl: {other:?}"),
    };
    let slice = &src[decl_span.start as usize..decl_span.end as usize];
    assert_eq!(slice, "unwrap rule stmt -> stmt;");
}

#[test]
fn error_missing_semicolon() {
    let src = r#"lowering Bad from "G.g4" to M in "m.asdl" {
    extern fn helper(x: token) -> identifier
    unwrap rule stmt -> stmt;
}
"#;
    let err = dbt_lower::parse_str("bad.lower", src).expect_err("should fail");
    insta::assert_snapshot!("error_missing_semicolon", render_miette(err));
}

#[test]
fn error_unexpected_token_in_rule_arm() {
    let src = r#"lowering Bad from "G.g4" to M in "m.asdl" {
    rule expr -> expr {
        a=expr =>
    }
}
"#;
    let err = dbt_lower::parse_str("bad_arm.lower", src).expect_err("should fail");
    insta::assert_snapshot!("error_unexpected_token_in_rule_arm", render_miette(err));
}

#[test]
fn error_invalid_string_escape() {
    let src = r#"lowering Bad from "G.g4" to M in "m.asdl" {
    rule r -> expr {
        A => unsupported!("bad \q escape"),
    }
}
"#;
    let err = dbt_lower::parse_str("bad_escape.lower", src).expect_err("should fail");
    insta::assert_snapshot!("error_invalid_string_escape", render_miette(err));
}

#[test]
fn error_invalid_header() {
    let src = r#"module Wrong from "G.g4" to M in "m.asdl" {}
"#;
    let err = dbt_lower::parse_str("bad_header.lower", src).expect_err("should fail");
    insta::assert_snapshot!("error_invalid_header", render_miette(err));
}

#[test]
fn self_hosted_frontend_is_a_fixed_point() {
    let manifest = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let spec_path = manifest.join("grammars/lowering.lower");
    let checked_in_path = manifest.join("src/frontend/lowering_lower_gen.rs");
    let compiled = dbt_lower::Config::new(&spec_path)
        .parser_mod("crate::frontend::parser_gen::loweringparser")
        .asdl_mod("crate::ast::arena")
        .compile()
        .expect("lowering.lower should compile cleanly");
    assert!(
        compiled.warnings.is_empty(),
        "expected 0 warnings compiling lowering.lower, found {}",
        compiled.warnings.len()
    );
    let checked_in =
        std::fs::read_to_string(&checked_in_path).expect("read checked-in lowering_lower_gen.rs");
    assert_eq!(
        compiled.rust_code, checked_in,
        "checked-in src/frontend/lowering_lower_gen.rs drifted from grammars/lowering.lower; run crates/dbt-lower/regen_frontend.sh"
    );
}
