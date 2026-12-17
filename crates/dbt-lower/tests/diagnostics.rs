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

#[test]
fn diag_coalesce_non_optional_lhs_rejected() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule comp_op(_) -> bin_op = Eq ?? NotEq;
}
"#;
    let err = dbt_lower::check_str("coalesce_non_opt.lower", src, mini_sql_dir())
        .expect_err("expected E137 rejecting `??` on non-optional LHS");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E137")
            && rendered.contains("requires an optional left operand"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_option_combinator_type_errors() {
    let bad_flatten = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? _=(BY NAME)? => q.flatten().is_some(),
        EXCEPT all=ALL? => all.is_some(),
    }
}
"#;
    let err = dbt_lower::check_str("bad_flatten.lower", bad_flatten, mini_sql_dir())
        .expect_err("expected E133 rejecting `.flatten()` on T?");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E133") && rendered.contains("nested optional receiver"),
        "unexpected diag:\n{rendered}"
    );

    let bad_and_then = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? _=(BY NAME)? => q.and_then(|t| t == ALL).is_some(),
        EXCEPT all=ALL? => all.is_some(),
    }
}
"#;
    let err = dbt_lower::check_str("bad_and_then.lower", bad_and_then, mini_sql_dir())
        .expect_err("expected E133 rejecting `.and_then` returning non-optional");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E133") && rendered.contains("must return an optional value"),
        "unexpected diag:\n{rendered}"
    );

    let bad_flat_map = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    entry rule object_name(first=id_ (DOT rest+=id_)*) -> object_name = {
        let xs = flat_map([first] ++ rest, |id| id);
        ObjectName { path: xs }
    };
}
"#;
    let err = dbt_lower::check_str("bad_flat_map.lower", bad_flat_map, mini_sql_dir())
        .expect_err("expected E131 rejecting `flat_map` returning non-list");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E131") && rendered.contains("must return a list"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn phase4_1_coalesce_cst_inference_and_presized_concat_fusion() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    extern rule expr(c) -> expr;
    extern rule group_by_clause(c) -> group_by;

    entry rule alter_stmt -> stmt {
        ALTER TABLE target=object_name RENAME new_name=id_ gb=group_by_clause? => {
            let resolved_gb = gb ?? GroupByAll;
            let chained: group_by = None ?? gb ?? resolved_gb;
            let _ = chained;
            RenameOp {
                op: RenameOp {
                    target,
                    new_name,
                    gb: Some(resolved_gb),
                    is_group_all: false,
                },
            }
        },
        ALTER .. => unsupported!("other"),
    }

    rule object_name(first=id_ (DOT rest+=id_)*) -> object_name =
        ObjectName { path: [first] ++ rest };
}
"#;
    dbt_lower::check_str("phase4_1_pos.lower", src, mini_sql_dir())
        .expect("phase 4.1 coalesce CST inference and concat fusion should typecheck");
    let compiled = dbt_lower::Config::new(mini_sql_dir().join("mini_sql.lower"))
        .compile()
        .expect("mini_sql.lower compiles");
    assert!(
        compiled.rust_code.contains("with_capacity_in(1usize +"),
        "expected single-allocation `[first] ++ rest` fusion in generated code"
    );
    assert!(
        compiled.rust_code.contains("with_capacity_in(__src_"),
        "expected pre-sized `with_capacity_in` on list map/flat_map"
    );
}

#[test]
fn diag_phase4_2_record_update_and_field_access_errors() {
    let sum_variant_update = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;
    entry rule add_expr -> expr {
        e=primary_expr => e,
        l=add_expr _=(PLUS | MINUS) r=add_expr => {
            let base = lower(l);
            let _ = r;
            BinaryOp { op: Add, ..base }
        },
    }
}
"#;
    let err = dbt_lower::check_str("sum_variant_upd.lower", sum_variant_update, mini_sql_dir())
        .expect_err("expected E127 rejecting `..base` on sum variant");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E127") && rendered.contains("cannot target sum variant"),
        "unexpected diag:\n{rendered}"
    );

    let unknown_sum_attr = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule primary_expr(c) -> expr;
    entry rule add_expr -> expr {
        e=primary_expr => {
            let lowered = lower(e);
            Expr { bogus: 1, ..lowered }
        },
        l=add_expr _=(PLUS | MINUS) r=add_expr => {
            let _ = r;
            l
        },
    }
}
"#;
    let err = dbt_lower::check_str("unknown_sum_attr.lower", unknown_sum_attr, mini_sql_dir())
        .expect_err("expected E127 rejecting unknown shared attribute");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E127") && rendered.contains("no shared attribute `bogus`"),
        "unexpected diag:\n{rendered}"
    );

    let field_on_cst = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    entry rule object_name(first=id_ (DOT rest+=id_)*) -> object_name = {
        let _ = rest;
        ObjectName { path: [first.name] }
    };
}
"#;
    let err = dbt_lower::check_str("field_on_cst.lower", field_on_cst, mini_sql_dir())
        .expect_err("expected E127 rejecting field access on raw @rule");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E127") && rendered.contains("raw CST node `@id_`"),
        "unexpected diag:\n{rendered}"
    );

    let tuple_oob = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule comp_op(_) -> bin_op = {
        let pair = (Eq, NotEq);
        pair.2
    };
}
"#;
    let err = dbt_lower::check_str("tuple_oob.lower", tuple_oob, mini_sql_dir())
        .expect_err("expected E127 rejecting out-of-bounds tuple index");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E127") && rendered.contains("out of bounds"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_phase4_3_choice_merging_and_tuple_group_errors() {
    let incompatible_union = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    extern rule alias_word(c) -> bin_op;
    entry rule tagged_items(head=(id_ | alias_word) ..) -> identifier = head;
}
"#;
    let err = dbt_lower::check_str("incompat_union.lower", incompatible_union, mini_sql_dir())
        .expect_err("expected E104 on heterogeneous rule union with incompatible target types");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E104") && rendered.contains("incompatible target"),
        "unexpected diag:\n{rendered}"
    );

    let missing_disjoint_branch = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    extern rule alias_word(c) -> identifier;
    entry rule tagged_items(
        head=(id_ | alias_word)
        rest+=(COMMA (name=id_ | name=alias_word | num=INT_LIT) _=(TAG id_)?)*
        EOF
    ) -> identifier* = [head] ++ map(rest, |(name, num)| match (name, num) {
        (Some(n), None) => n,
    });
}
"#;
    let err = dbt_lower::check_str(
        "missing_disjoint.lower",
        missing_disjoint_branch,
        mini_sql_dir(),
    )
    .expect_err("expected E204 catching missing `(None, Some(_))` branch");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E204") && rendered.contains("(None, Some(_))"),
        "unexpected diag:\n{rendered}"
    );

    let unconsumed_inside_tuple_group = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    extern rule alias_word(c) -> identifier;
    entry rule tagged_items(
        head=(id_ | alias_word)
        rest+=(COMMA (name=id_ | name=alias_word | num=INT_LIT) (TAG id_)?)*
        EOF
    ) -> identifier* = [head] ++ map(rest, |(name, num)| match (name, num) {
        (Some(n), _) => n,
        (_, Some(_)) => head,
    });
}
"#;
    let err = dbt_lower::check_str(
        "unconsumed_in_tuple_group.lower",
        unconsumed_inside_tuple_group,
        mini_sql_dir(),
    )
    .expect_err("expected E202 catching unconsumed `(TAG id_)?` inside TupleGroup");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E202") && rendered.contains("subrule `id_`"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn phase4_4_local_fn_grouped_rules_or_arms_and_ebnf_polish() {
    let src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;
    extern fn parse_i32(tok: token) -> Result<int>;

    fn to_ident_expr(id: identifier) -> expr = Ident { name: id };

    fn fallible_num(tok: token) -> expr = IntLit { value: parse_i32(tok) };

    default rule (id_ | alias_word) -> identifier {
        tok @ _ => unquote_ident(tok),
    }

    entry rule tagged_items(
        head=(id_ | alias_word)
        rest+=(COMMA (name=id_ | name=alias_word | num=INT_LIT) (TAG _=id_)?)*
        EOF
    ) -> expr* = [to_ident_expr(head)] ++ map(rest, |(name, num)| match (name, num) {
        (Some(n), None) => to_ident_expr(n),
        (None, Some(k)) => fallible_num(k),
    });

    entry rule alter_stmt -> stmt {
        ALTER TABLE _ RENAME _ _? => unsupported!("rename"),
        ALTER VIEW _ | ALTER SCHEMA _ => unsupported!("other"),
    }

    entry rule set_expr(first=select_core pairs+=(op=set_op rhs=select_core)*) -> query_body =
        fold_left(first, pairs, |acc, (op, _rhs)| match op {
            UNION _=(ALL | DISTINCT)? (_=BY _=NAME)? | EXCEPT _=ALL? => acc,
        });

    extern rule select_core(c) -> query_body;
}
"#;
    let out = dbt_lower::check_str("phase4_4_pos.lower", src, mini_sql_dir())
        .expect("phase 4.4 constructs should typecheck cleanly");
    assert!(
        out.warnings.is_empty(),
        "expected 0 warnings, got: {:?}",
        out.warnings
    );
}

#[test]
fn diag_phase4_4_unused_bindings_and_or_arm_mismatch() {
    let unused_token = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? by_name=(BY NAME)? => by_name.is_some(),
        EXCEPT all=ALL? => all.is_some(),
    }
}
"#;
    let err = dbt_lower::check_str("unused_tok.lower", unused_token, mini_sql_dir())
        .expect_err("expected E202 on unused token binding `q`");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E202") && rendered.contains("bound EBNF element `q:"),
        "unexpected diag:\n{rendered}"
    );

    let unused_presence = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? by_name=(BY NAME)? => q.is_some(),
        EXCEPT all=ALL? => all.is_some(),
    }
}
"#;
    let err = dbt_lower::check_str("unused_pres.lower", unused_presence, mini_sql_dir())
        .expect_err("expected E202 on unused presence group `by_name`");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E202") && rendered.contains("bound EBNF element `by_name:"),
        "unexpected diag:\n{rendered}"
    );

    let unused_locals = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? _=(BY NAME)? => {
            let unused_let = true;
            match q {
                Some(unused_pat) => true,
                None => false,
            }
        },
        EXCEPT all=ALL? => all.map(|unused_param| true) ?? false,
    }
}
"#;
    let out = dbt_lower::check_str("unused_locals.lower", unused_locals, mini_sql_dir())
        .expect("unused local bindings emit W203 warnings");
    assert_eq!(out.warnings.len(), 3, "expected 3 W203 warnings");
    let joined = out
        .warnings
        .into_iter()
        .map(render_diag)
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        joined.contains("unused `let` binding `unused_let`")
            && joined.contains("unused pattern binding `unused_pat`")
            && joined.contains("unused closure parameter `unused_param`"),
        "unexpected W203 warnings:\n{joined}"
    );

    let bad_or_arm = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    extern rule object_name(c) -> object_name;
    entry rule alter_stmt -> stmt {
        ALTER TABLE _ RENAME _ _? => unsupported!("rename"),
        ALTER VIEW v=object_name | ALTER SCHEMA _ => {
            let _ = v;
            unsupported!("other")
        },
    }
}
"#;
    let err = dbt_lower::check_str("bad_or_arm.lower", bad_or_arm, mini_sql_dir())
        .expect_err("expected E138 rejecting mismatched bindings across `|` rule arm");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E138") && rendered.contains("mismatched bindings across `|`"),
        "unexpected diag:\n{rendered}"
    );
}

#[test]
fn diag_phase5_1_polish_positive_and_negative() {
    let valid_src = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern fn unquote_ident(tok: token) -> identifier;
    default rule id_ -> identifier {
        JINJA_VAR => unsupported!("jinja"),
        tok @ _ => unquote_ident(tok),
    }
    entry rule object_name(first=id_ (DOT rest+=id_)*) -> object_name = {
        let last_from_coalesce: identifier =
            fold_left(None, rest, |_acc, item| Some(lower(item))) ?? first;
        let last_annotated =
            fold_left(None, rest, |_acc: identifier?, item| Some(lower(item)));
        let _chosen = if matches!(last_annotated, Some("a" | "b")) {
            1
        } else if matches!(last_annotated, Some("c" | "d")) {
            2
        } else {
            3
        };
        let _fused = last_annotated.map(|id| [id, last_from_coalesce]) ?? [first];
        ObjectName { path: [first] ++ rest }
    };
}
"#;
    let compiled = dbt_lower::compile_str(
        "phase5_1_pos.lower",
        valid_src,
        mini_sql_dir(),
        "crate::parser_gen",
        "crate::ast",
    )
    .expect("phase 5.1 positive constructs should compile cleanly");
    assert!(
        !compiled.rust_code.contains("Some({ let mut __list"),
        "expected opt.map(|x| a) ?? b to fuse without wrapping in Some(...):\n{}",
        compiled.rust_code
    );

    let bad_nested_or = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    entry rule object_name(first=id_ (DOT rest+=id_)*) -> object_name = {
        let opt: identifier? = Some(first);
        let _ = match opt {
            Some("a" | x) => x,
            None => first,
        };
        ObjectName { path: [first] ++ rest }
    };
}
"#;
    let err = dbt_lower::check_str("bad_nested_or.lower", bad_nested_or, mini_sql_dir())
        .expect_err("expected E138 on mismatched bindings in nested PatOr");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E138"),
        "unexpected diag:\n{rendered}"
    );

    let non_exhaustive_nested_or = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? _=(BY NAME)? => match q {
            Some(ALL) => true,
        },
        EXCEPT _=ALL? => false,
    }
}
"#;
    let err = dbt_lower::check_str(
        "non_exh_nested_or.lower",
        non_exhaustive_nested_or,
        mini_sql_dir(),
    )
    .expect_err("expected E204");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E204"),
        "unexpected diag:\n{rendered}"
    );

    let exhaustive_nested_or_dead = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    entry rule set_op -> bool {
        UNION q=(ALL | DISTINCT)? _=(BY NAME)? => match q {
            Some(ALL | DISTINCT) => true,
            Some(ALL) => false,
            None => false,
        },
        EXCEPT _=ALL? => false,
    }
}
"#;
    let out = dbt_lower::check_str(
        "nested_or_dead.lower",
        exhaustive_nested_or_dead,
        mini_sql_dir(),
    )
    .expect("exhaustive nested PatOr should succeed with dead-arm warning");
    assert_eq!(out.warnings.len(), 1, "expected 1 dead-arm warning");
    assert!(
        render_diag(out.warnings.into_iter().next().unwrap()).contains("dbt_lower::W202"),
        "expected W202 dead arm warning"
    );

    let bad_closure_ann = r#"lowering MiniSql from "MiniSqlParser.g4" to MiniSql in "mini_sql.asdl" {
    extern rule id_(c) -> identifier;
    entry rule object_name(first=id_ (DOT rest+=id_)*) -> object_name = {
        let _ = map(rest, |x: bool| x);
        ObjectName { path: [first] ++ rest }
    };
}
"#;
    let err = dbt_lower::check_str("bad_closure_ann.lower", bad_closure_ann, mini_sql_dir())
        .expect_err("expected E110 on mismatched closure param annotation");
    let rendered = render_diag(err);
    assert!(
        rendered.contains("dbt_lower::E110"),
        "unexpected diag:\n{rendered}"
    );
}
