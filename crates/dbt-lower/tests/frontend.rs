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

const PLAN_SNOWFLAKE_SKETCH: &str = r#"
lowering Snowflake from "SnowflakeParser.g4" to Sql in "sql.asdl" {

    // Rust escape hatches (methods on generated `trait SnowflakeLoweringContext<'i, 'a>`)
    extern fn unquote_ident(tok: token) -> identifier;
    extern fn canonical_number(tok: token) -> string;
    extern fn decode_sf_string(tok: token) -> Result<string>;
    extern fn dispatch_type(ctx: @data_type) -> Result<data_type>;

    // Rule-level escape hatch for incremental bring-up or gnarly walks
    extern rule match_recognize(c) -> table_factor;

    // 270-alternative keyword-union rules: intercept special tokens, wildcard the rest
    default rule id_ -> identifier {
        JINJA_VAR => unsupported!("id_: jinja template"),
        tok @ _   => unquote_ident(tok),
    }
    unwrap rule (id_tbl | id_col | id_func | id_any | alias_as | alias_noas) -> identifier;
    rule id_list(IDs=id_ (COMMA IDs=id_)*) -> identifier* = IDs;

    // Entry rule and 1-line unwrapping across all 19 single-child `stmt` alternatives!
    entry rule root(first=stmt (SEMICOLON+ rest+=stmt)* SEMICOLON* EOF) -> file =
        File { statements: [first] ++ rest };

    unwrap rule stmt -> stmt;

    // Exhaustive token -> ASDL simple-sum mapping
    rule comparison_op -> binary_op = token_map {
        EQ | EQEQ => Eq, NE => NotEq, LT => Lt, LE => LtEq, GT => Gt, GE => GtEq,
    };

    // Flat EBNF repetition -> left-folded binary AST (`set_term (set_op set_term)*`)
    rule set_expr(first=set_term (ops+=set_op terms+=set_term)*) -> query_body =
        fold_left(first, zip(ops, terms), |acc, (op, rhs)| match op {
            UNION q=(ALL | DISTINCT)? by_name=(BY NAME)? => SetOperation {
                op: Union,
                all: matches!(q, Some(ALL)),
                by_name: by_name.is_some(),
                left: acc,
                right: rhs,
            },
            kind=(EXCEPT | MINUS | INTERSECT) all=ALL? => SetOperation {
                op: match kind { INTERSECT => Intersect, EXCEPT | MINUS => Except },
                all: all.is_some(),
                left: acc,
                right: rhs,
            },
        });

    // Unlabeled left-recursive `expr` + left-factored `pred_suffix*` chain
    rule expr -> expr {
        (NOT | BANG) e=expr         => UnaryOp  { op: Not, operand: e },
        EXISTS LPAREN q=query RPAREN => Exists   { q },
        base=arith_expr suffixes=pred_suffix* =>
            fold_left(base, suffixes, |acc, s| lower pred_suffix(s, left = acc, span = @span)),
        l=expr AND r=expr           => BinaryOp { left: l, op: And, right: r },
        l=expr OR  r=expr           => BinaryOp { left: l, op: Or,  right: r },
    }

    rule pred_suffix(left: expr, span: span) -> expr {
        op=comparison_op rhs=arith_expr =>
            BinaryOp { span, left, op, right: rhs },
        IS not=NOT? NULL =>
            IsNull { span, e: left, negated: not.is_some() },
        IS not=NOT? DISTINCT FROM rhs=arith_expr =>
            IsDistinctFrom { span, left, right: rhs, negated: not.is_some() },
        not=NOT? BETWEEN low=arith_expr AND high=arith_expr =>
            Between { span, e: left, negated: not.is_some(), low, high },
    }

    // SLL-factored `paren_body`: `(SELECT ...)`, `(e)`, `(e1, e2)`, `((SELECT 1) UNION ...)`
    rule paren_body -> expr {
        q=query_unparenthesized => Subquery { q },
        first=expr (COMMA rest+=expr)* tail=query_tail? => match (rest, tail) {
            ([], None)    => first,
            (items, None) => Tuple { items: [first] ++ items },
            ([], Some(t)) => match lower(first) {
                Subquery { q } => Subquery { q: lower query_tail(t, base = q) },
                _              => unsupported!("paren_body: query_tail on non-query expr"),
            },
            _ => unsupported!("paren_body: query_tail on tuple"),
        },
    }

    // Unlabeled `arith_expr` alternatives (including `(+)`, `::`, and `:` path chains)
    rule arith_expr -> expr {
        e=primary_expr                                 => e,
        e=arith_expr LPAREN PLUS RPAREN                => OuterJoinMarker { e },
        e=arith_expr DCOLON to=cast_type               => Cast { e, to, safe: false },
        e=arith_expr COLLATE s=STR                     => Collate { e, collation: decode_sf_string(s) },
        l=arith_expr op=(PLUS | DASH | DPIPE) r=arith_expr => BinaryOp {
            left: l,
            op: match op { PLUS => Add, DASH => Sub, DPIPE => Concat },
            right: r,
        },
    }

    // Factored `create_stmt` TABLE header -> `create_table_body` with 25-field ASDL defaults
    rule create_stmt -> stmt {
        CREATE rep=or_replace? kind=table_kind? TABLE
        ine1=if_not_exists? name=object_ref ine2=if_not_exists? body=create_table_body =>
            lower create_table_body(
                body,
                name = name,
                replace = rep.is_some(),
                kind = kind,
                if_not_exists = ine1.is_some() || ine2.is_some(),
            ),
    }

    rule create_table_body(
        name: identifier*, replace: bool, kind: @table_kind?, if_not_exists: bool
    ) -> stmt {
        CLONE src=object_ref tt=time_travel? props=table_property* => CreateTable {
            name,
            replace,
            if_not_exists,
            temporary: is_temp_kind(kind),
            source: AsClone { span: span_of(src), name: src, as_of: lower_clone_tt(tt) },
            options: lower_table_props(props),
        },
    }
}
"#;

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
