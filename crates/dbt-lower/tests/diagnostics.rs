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
fn diag_missing_outer_alternative_level_1() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;
    extern fn parse_i32(tok: token) -> Result<int>;
    extern fn decode_str(tok: token) -> Result<string>;

    default rule id_ -> identifier {
        tok @ _ => unquote_ident(tok),
    }

    entry rule expr(base=add_expr suffixes=pred_suffix*) -> expr =
        fold_left(base, suffixes, |acc, s| lower pred_suffix(s, left = acc, span = @span));

    rule pred_suffix(left: expr, span: span) -> expr {
        op=comp_op rhs=add_expr => BinaryOp { span, left, op, right: rhs },
        IS not=NOT? NULL => IsNull { span, e: left, negated: not.is_some() },
    }

    rule comp_op -> bin_op = token_map {
        EQ => Eq, NE => NotEq, LT => Lt, GT => Gt,
    };

    rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr op=(PLUS | MINUS) r=add_expr => BinaryOp {
            left: l,
            op: match op { PLUS => Add, MINUS => Sub },
            right: r,
        },
    }

    extern rule primary_expr(c) -> expr;
}
"#;
    let err = dbt_lower::check_str("missing_alt.lower", src, mini_sql_dir())
        .expect_err("expected Level-1 missing alternative error");
    insta::assert_snapshot!("diag_missing_outer_alternative", render_diag(err));
}

#[test]
fn diag_unconsumed_optional_clause_level_2() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;
    extern rule expr(c) -> expr;

    default rule id_ -> identifier {
        tok @ _ => unquote_ident(tok),
    }

    entry rule select_core(
        SELECT first=expr (COMMA rest+=expr)* (FROM tbl=id_)?
    ) -> query_body = Select {
        projection: [first] ++ rest,
        from_table: tbl,
    };
}
"#;
    let err = dbt_lower::check_str("unconsumed_opt.lower", src, mini_sql_dir())
        .expect_err("expected Level-2 unconsumed optional clause error");
    insta::assert_snapshot!("diag_unconsumed_optional_clause", render_diag(err));
}

#[test]
fn diag_non_exhaustive_token_map() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule comp_op -> bin_op = token_map {
        EQ => Eq,
        NE => NotEq,
        LT => Lt,
    };
}
"#;
    let err = dbt_lower::check_str("incomplete_token_map.lower", src, mini_sql_dir())
        .expect_err("expected non-exhaustive token_map error");
    insta::assert_snapshot!("diag_non_exhaustive_token_map", render_diag(err));
}

#[test]
fn diag_non_exhaustive_token_choice_match() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr op=(PLUS | MINUS) r=add_expr => BinaryOp {
            left: l,
            op: match op {
                PLUS => Add,
            },
            right: r,
        },
    }
}
"#;
    let err = dbt_lower::check_str("incomplete_token_match.lower", src, mini_sql_dir())
        .expect_err("expected non-exhaustive token-choice match error");
    insta::assert_snapshot!("diag_non_exhaustive_token_choice_match", render_diag(err));
}

#[test]
fn diag_missing_required_asdl_field() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr _=(PLUS | MINUS) r=add_expr => BinaryOp {
            left: l,
            right: r,
        },
    }
}
"#;
    let err = dbt_lower::check_str("missing_asdl_field.lower", src, mini_sql_dir())
        .expect_err("expected missing required ASDL field error");
    insta::assert_snapshot!("diag_missing_required_asdl_field", render_diag(err));
}

#[test]
fn diag_pat_ident_uppercase_typo() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr op=(PLUS | MINUS) r=add_expr => BinaryOp {
            left: l,
            op: match op {
                PLUS => Add,
                MINUSS => Sub,
            },
            right: r,
        },
    }
}
"#;
    let err = dbt_lower::check_str("pat_ident_typo.lower", src, mini_sql_dir())
        .expect_err("expected PatIdent uppercase typo error");
    insta::assert_snapshot!("diag_pat_ident_uppercase_typo", render_diag(err));
}

#[test]
fn diag_dead_arms_in_match_and_token_map() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr op=(PLUS | MINUS) r=add_expr => BinaryOp {
            left: l,
            op: match op {
                PLUS => Add,
                MINUS => Sub,
                _ => Add,
            },
            right: r,
        },
    }

    entry rule comp_op -> bin_op = token_map {
        EQ => Eq,
        _ => NotEq,
        GT => Gt,
    };
}
"#;
    let out = dbt_lower::check_str("dead_arms.lower", src, mini_sql_dir())
        .expect("dead arms produce warnings, not hard errors");
    assert_eq!(out.warnings.len(), 2, "expected 2 dead-arm warnings");
    let rendered = out
        .warnings
        .into_iter()
        .map(render_diag)
        .collect::<Vec<_>>()
        .join("\n");
    insta::assert_snapshot!("diag_dead_arms", rendered);
}

#[test]
fn diag_unused_cst_subrule_binding() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule add_expr(c) -> expr;
    extern rule comp_op(c) -> bin_op;

    entry rule pred_suffix(left: expr, span: span) -> expr {
        _ rhs=add_expr => left,
        IS not=NOT? NULL => IsNull { span, e: left, negated: not.is_some() },
        not=NOT? BETWEEN low=add_expr AND high=add_expr =>
            Between { span, e: left, negated: not.is_some(), low, high },
    }
}
"#;
    let err = dbt_lower::check_str("unused_cst.lower", src, mini_sql_dir())
        .expect_err("expected unused CST subrule binding error");
    insta::assert_snapshot!("diag_unused_cst_subrule_binding", render_diag(err));
}

#[test]
fn diag_token_const_as_runtime_value_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;

    entry rule comp_op(op=(EQ | NE | LT | GT)) -> identifier = unquote_ident(EQ);
}
"#;
    let err = dbt_lower::check_str("tok_const_val.lower", src, mini_sql_dir())
        .expect_err("expected E123 rejecting bare token constant as runtime value");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E123")
            && rendered.contains("cannot be used as a runtime token value"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_unconstrained_let_none_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule comp_op(_) -> bin_op = {
        let x = None;
        Eq
    };
}
"#;
    let err = dbt_lower::check_str("unconstrained_none.lower", src, mini_sql_dir())
        .expect_err("expected E141 on unconstrained `let x = None;`");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E141") && rendered.contains("cannot infer concrete type"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_cst_rule_equality_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr _=(PLUS | MINUS) r=add_expr => if l == r { l } else { r },
    }
}
"#;
    let err = dbt_lower::check_str("cst_eq.lower", src, mini_sql_dir())
        .expect_err("expected E142 rejecting raw @rule == @rule");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E142")
            && rendered.contains("cannot be compared with `==`/`!=`"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_or_pattern_mismatched_types_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule literal(c) -> expr;
    extern rule id_(c) -> identifier;
    extern rule paren_body(c) -> expr;

    entry rule primary_expr -> expr {
        lit=literal => match lower(lit) {
            IntLit { value: x } | StrLit { value: x } => IntLit { value: x },
            other => other,
        },
        name=id_ => Ident { name },
        LPAREN body=paren_body RPAREN => body,
    }
}
"#;
    let err = dbt_lower::check_str("or_pat_ty.lower", src, mini_sql_dir())
        .expect_err("expected E138 on OR-pattern with mismatched binding types");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E138")
            && rendered.contains("mismatched types across OR-pattern"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_duplicate_pattern_binding_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr op=(PLUS | MINUS) r=add_expr => match (lower(l), op) {
            (x, x) => x,
        },
    }
}
"#;
    let err = dbt_lower::check_str("dup_pat_bind.lower", src, mini_sql_dir())
        .expect_err("expected E120 on duplicate pattern binding `(x, x)`");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E120") && rendered.contains("bound more than once"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_binding_inside_matches_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? _=(BY NAME)? => matches!(q, Some(all)),
        EXCEPT all=ALL? => all.is_some(),
    }
}
"#;
    let err = dbt_lower::check_str("bind_in_matches.lower", src, mini_sql_dir())
        .expect_err("expected E139 rejecting binding inside matches!");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E139") && rendered.contains("not allowed inside `matches!`"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_unbound_token_choice_level_2() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;

    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr (PLUS | MINUS) r=add_expr => BinaryOp {
            left: l,
            op: Add,
            right: r,
        },
    }
}
"#;
    let err = dbt_lower::check_str("unbound_choice.lower", src, mini_sql_dir())
        .expect_err("expected E202 rejecting unbound (PLUS | MINUS) choice");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E202") && rendered.contains("PLUS | MINUS"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_shadowed_inner_let_does_not_mark_outer_cst_binding_used() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule add_expr(c) -> expr;
    extern rule comp_op(c) -> bin_op;

    entry rule pred_suffix(left: expr, span: span) -> expr {
        _ rhs=add_expr => {
            let rhs = left;
            rhs
        },
        IS not=NOT? NULL => IsNull { span, e: left, negated: not.is_some() },
        not=NOT? BETWEEN low=add_expr AND high=add_expr =>
            Between { span, e: left, negated: not.is_some(), low, high },
    }
}
"#;
    let err = dbt_lower::check_str("shadowed_unused.lower", src, mini_sql_dir())
        .expect_err("expected E202 even when inner `let rhs` shadows outer `rhs`");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E202") && rendered.contains("rhs: @add_expr"),
        "unexpected diag:\n{rendered}"
    );
}
