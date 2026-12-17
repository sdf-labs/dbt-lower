//! End-to-end Phase 2 witness crate compiling generated `--static-dfa-only` parser +
//! `dbt-asdl` arena trees + `dbt-lower` lowering code.

#[allow(
    missing_docs,
    missing_debug_implementations,
    dead_code,
    unused_imports,
    unused_qualifications,
    clippy::all
)]
pub mod ast {
    pub(crate) mod shared {
        include!(concat!(env!("OUT_DIR"), "/mini_sql_ast.rs"));
    }
    pub mod arena {
        include!(concat!(env!("OUT_DIR"), "/mini_sql_ast_arena.rs"));
    }
    pub mod owned {
        include!(concat!(env!("OUT_DIR"), "/mini_sql_ast_owned.rs"));
    }
    mod gen_sexpr {
        include!(concat!(env!("OUT_DIR"), "/mini_sql_ast_sexpr.rs"));
    }
    pub(crate) mod gen_views {
        include!(concat!(env!("OUT_DIR"), "/mini_sql_ast_views.rs"));
    }
    pub use gen_views::*;
    pub use shared::*;
}
pub(crate) use ast::{arena, gen_views, owned, shared};

#[allow(
    non_snake_case,
    non_camel_case_types,
    non_upper_case_globals,
    missing_debug_implementations,
    unused_braces,
    unused_parens,
    unused_qualifications,
    dead_code,
    clippy::all
)]
pub mod parser_gen {
    pub mod minisqllexer {
        include!(concat!(env!("OUT_DIR"), "/mini_sql_parser/minisqllexer.rs"));
    }
    pub mod minisqlparserlistener {
        include!(concat!(
            env!("OUT_DIR"),
            "/mini_sql_parser/minisqlparserlistener.rs"
        ));
    }
    pub mod minisqlparser {
        include!(concat!(
            env!("OUT_DIR"),
            "/mini_sql_parser/minisqlparser.rs"
        ));
    }
}

pub mod lower_gen {
    include!(concat!(env!("OUT_DIR"), "/mini_sql_lower.rs"));
}

use std::borrow::Cow;

use bumpalo::Bump;
use bumpalo::collections::Vec as BVec;
use dbt_antlr_runtime::common_token_stream::CommonTokenStream;
use dbt_antlr_runtime::parser_rule_context::ParserRuleContext;
use dbt_antlr_runtime::token::{CommonToken, Token};
use dbt_antlr_runtime::token_factory::CommonTokenFactory;
use dbt_antlr_runtime::{Arena, InputStream};
use dbt_asdl::{Identifier, Sexpr};

use crate::ast::Span;
use crate::ast::arena::{ColumnDef, Stmt, StmtRef, TableConstraint, stmt};
use crate::lower_gen::{MiniSqlLoweringContext, lower_root};
use crate::parser_gen::minisqllexer::MiniSqlLexer;
use crate::parser_gen::minisqlparser::{Drop_stmtContextAll, Drop_stmtContextAttrs, MiniSqlParser};

/// Lowering error returned by `unsupported!(...)` or lexical decode errors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LowerError {
    /// Human-readable error description.
    pub message: String,
    /// Span where lowering stopped.
    pub span: Span,
}

struct WitnessCtx<'a> {
    bump: &'a Bump,
}

impl<'i, 'a> MiniSqlLoweringContext<'i, 'a> for WitnessCtx<'a> {
    type Error = LowerError;

    fn unsupported<'p>(
        &self,
        node: &'p dyn ParserRuleContext<'i, 'p>,
        msg: Cow<'static, str>,
    ) -> Self::Error
    where
        'i: 'p,
    {
        LowerError {
            message: msg.into_owned(),
            span: self.span_of(node),
        }
    }

    fn bump(&self) -> &'a Bump {
        self.bump
    }

    fn span_of<'p>(&self, node: &'p dyn ParserRuleContext<'i, 'p>) -> Span
    where
        'i: 'p,
    {
        let start = node.start().get_start_index().max(0) as i32;
        let end = (node.stop().get_stop_index() + 1).max(start as isize) as i32;
        Span { start, end }
    }

    fn token_span(&self, tok: &CommonToken<'i>) -> Span {
        let start = tok.get_start_index().max(0) as i32;
        let end = (tok.get_stop_index() + 1).max(start as isize) as i32;
        Span { start, end }
    }

    fn unquote_ident<'p>(&self, tok: &'p CommonToken<'i>) -> Identifier
    where
        'i: 'p,
    {
        let raw = tok.get_text();
        if let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
            Identifier::from(inner)
        } else {
            Identifier::from(&raw.to_ascii_lowercase())
        }
    }

    fn parse_i32<'p>(&self, tok: &'p CommonToken<'i>) -> Result<i32, Self::Error>
    where
        'i: 'p,
    {
        tok.get_text().parse::<i32>().map_err(|e| LowerError {
            message: format!("invalid int: {e}"),
            span: self.token_span(tok),
        })
    }

    fn decode_str<'p>(&self, tok: &'p CommonToken<'i>) -> Result<&'a str, Self::Error>
    where
        'i: 'p,
    {
        let raw = tok.get_text();
        let inner = raw
            .strip_prefix('\'')
            .and_then(|s| s.strip_suffix('\''))
            .ok_or_else(|| LowerError {
                message: "malformed string literal".to_owned(),
                span: self.token_span(tok),
            })?;
        Ok(self.bump.alloc_str(&inner.replace("\\'", "'")))
    }

    fn collect_table_elems(
        &self,
        items: BVec<'a, (Option<ColumnDef>, Option<TableConstraint>)>,
    ) -> (BVec<'a, ColumnDef>, BVec<'a, TableConstraint>) {
        let mut cols = BVec::new_in(self.bump);
        let mut cons = BVec::new_in(self.bump);
        for (c, k) in items {
            if let Some(col) = c {
                cols.push(col);
            }
            if let Some(con) = k {
                cons.push(con);
            }
        }
        (cols, cons)
    }

    fn lower_drop_stmt<'p>(&self, c: &'p Drop_stmtContextAll<'i, 'p>) -> StmtRef<'a>
    where
        'i: 'p,
    {
        let name_ctx = c.id_().expect("drop table name");
        let name = Identifier::from(&name_ctx.get_text().to_ascii_lowercase());
        let if_exists = c.if_exists().is_some();
        let span = self.span_of(c);
        self.bump
            .alloc(Stmt::DropTable(self.bump.alloc(stmt::DropTable {
                span,
                name,
                if_exists,
            })))
    }
}

/// Parses and lowers a MiniSql string, returning its canonical ASDL S-expression.
pub fn parse_and_lower_sexpr(sql: &str) -> Result<String, LowerError> {
    let bump = Bump::new();
    let ctx = WitnessCtx { bump: &bump };
    let file_ref = Arena::with(|parse_arena| {
        let lexer = MiniSqlLexer::<_, CommonTokenFactory>::new(parse_arena, InputStream::new(sql));
        let tokens = CommonTokenStream::new(lexer);
        let mut parser = MiniSqlParser::new(parse_arena, tokens);
        let root = parser.root().expect("MiniSql parses");
        lower_root(&ctx, root)
    })?;
    Ok(file_ref.to_owned().to_sexpr())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower_gen::lower_tagged_items;

    #[test]
    fn lowers_select_with_predicates_arithmetic_and_literals() {
        let out =
            parse_and_lower_sexpr("SELECT a + 1 - 2, 'hi\\'s', NULL FROM \"MyTbl\" WHERE x != 10")
                .expect("lower select");
        assert_eq!(
            out,
            "(File (statements [(QueryStmt (body (Select (projection [(BinaryOp (left (BinaryOp (left (Ident (name \"a\"))) (op Add) (right (IntLit (value 1))))) (op Sub) (right (IntLit (value 2)))) (StrLit (value \"hi's\")) NullLit]) (from_table \"MyTbl\") (filter (BinaryOp (left (Ident (name \"x\"))) (op NotEq) (right (IntLit (value 10))))))))]))"
        );
    }

    #[test]
    fn lowers_set_ops_fold_left_zip_and_inline_cst_match() {
        let out = parse_and_lower_sexpr(
            "SELECT 1 UNION ALL BY NAME SELECT 2 UNION DISTINCT SELECT 3 EXCEPT SELECT 4",
        )
        .expect("lower set ops");
        assert_eq!(
            out,
            "(File (statements [(QueryStmt (body (SetOperation (op Except) (left (SetOperation (op Union) (left (SetOperation (op Union) (all true) (by_name true) (left (Select (projection [(IntLit (value 1))]))) (right (Select (projection [(IntLit (value 2))]))))) (right (Select (projection [(IntLit (value 3))]))))) (right (Select (projection [(IntLit (value 4))]))))))]))"
        );
    }

    #[test]
    fn lowers_between_and_is_null_with_inherited_params() {
        let out =
            parse_and_lower_sexpr("SELECT x NOT BETWEEN 1 AND 5, y IS NOT NULL, z IS NULL FROM t")
                .expect("lower predicates");
        assert_eq!(
            out,
            "(File (statements [(QueryStmt (body (Select (projection [(Between (e (Ident (name \"x\"))) (negated true) (low (IntLit (value 1))) (high (IntLit (value 5)))) (IsNull (e (Ident (name \"y\"))) (negated true)) (IsNull (e (Ident (name \"z\"))))]) (from_table \"t\"))))]))"
        );
    }

    #[test]
    fn lowers_post_lowering_ast_match_in_paren_body() {
        let out = parse_and_lower_sexpr("SELECT (SELECT 1), ((SELECT 2)), (1, 2, 3)")
            .expect("lower paren_body");
        assert_eq!(
            out,
            "(File (statements [(QueryStmt (body (Select (projection [(Subquery (body (Select (projection [(IntLit (value 1))])))) (WrappedSubquery (body (Select (projection [(IntLit (value 2))])))) (Tuple (items [(IntLit (value 1)) (IntLit (value 2)) (IntLit (value 3))]))]))))]))"
        );
    }

    #[test]
    fn lowers_create_table_with_u64_lookahead_and_tuple_lifting() {
        let both = parse_and_lower_sexpr(
            "CREATE OR REPLACE TEMP TABLE IF NOT EXISTS users (id INT NOT NULL, name TEXT, CONSTRAINT pk PRIMARY KEY (id)) TAG owner TAG 42",
        )
        .expect("lower create table with both tags");
        assert_eq!(
            both,
            "(File (statements [(CreateTable (name \"users\") (replace true) (temporary true) (if_not_exists true) (columns [(ColumnDef (name \"id\") (data_type \"int\") (not_null true)) (ColumnDef (name \"name\") (data_type \"text\"))]) (constraints [(TableConstraint (name \"pk\") (column \"id\"))]) (tag_name \"owner\") (tag_num 42))]))"
        );

        let only_num = parse_and_lower_sexpr("CREATE TABLE users IF NOT EXISTS (id INT) TAG 99")
            .expect("lower create table with only numeric tag");
        assert_eq!(
            only_num,
            "(File (statements [(CreateTable (name \"users\") (if_not_exists true) (columns [(ColumnDef (name \"id\") (data_type \"int\"))]) (tag_num 99))]))"
        );

        let only_name = parse_and_lower_sexpr("CREATE TABLE users (id INT) TAG key")
            .expect("lower create table with keyword-as-ident tag");
        assert_eq!(
            only_name,
            "(File (statements [(CreateTable (name \"users\") (columns [(ColumnDef (name \"id\") (data_type \"int\"))]) (tag_name \"key\"))]))"
        );

        let neither = parse_and_lower_sexpr("CREATE TABLE users (id INT)")
            .expect("lower create table with no tags");
        assert_eq!(
            neither,
            "(File (statements [(CreateTable (name \"users\") (columns [(ColumnDef (name \"id\") (data_type \"int\"))]))]))"
        );
    }

    #[test]
    fn lowers_extern_rule_and_multi_statement_file() {
        let out = parse_and_lower_sexpr("DROP TABLE IF EXISTS old_tbl;; SELECT 1;")
            .expect("lower multi stmt");
        assert_eq!(
            out,
            "(File (statements [(DropTable (name \"old_tbl\") (if_exists true)) (QueryStmt (body (Select (projection [(IntLit (value 1))]))))]))"
        );
    }

    #[test]
    fn reports_unsupported_for_jinja_and_grant() {
        let jinja_err =
            parse_and_lower_sexpr("SELECT {{ col }} FROM t").expect_err("jinja unsupported");
        assert_eq!(jinja_err.message, "id_: jinja template");

        let grant_err = parse_and_lower_sexpr("GRANT SELECT ON t").expect_err("grant unsupported");
        assert_eq!(grant_err.message, "grant_stmt");
    }

    #[test]
    fn lowers_alter_rename_with_unit_compound_sum_plain_non_copy_product_and_prefix_rest() {
        let with_all =
            parse_and_lower_sexpr("ALTER TABLE db.sch.old_tbl RENAME new_tbl GROUP BY ALL")
                .expect("lower alter table with GROUP BY ALL");
        assert_eq!(
            with_all,
            "(File (statements [(RenameOp (op (RenameOp (target (ObjectName (path [\"db\" \"sch\" \"old_tbl\"]))) (new_name \"new_tbl\") (gb GroupByAll) (is_group_all true))))]))"
        );

        let with_exprs = parse_and_lower_sexpr("ALTER TABLE tbl RENAME tbl2 GROUP BY a, 1")
            .expect("lower alter table with GROUP BY exprs");
        assert_eq!(
            with_exprs,
            "(File (statements [(RenameOp (op (RenameOp (target (ObjectName (path [\"tbl\"]))) (new_name \"tbl2\") (gb (GroupByExprs (exprs [(Ident (name \"a\")) (IntLit (value 1))]))))))]))"
        );

        let view_err = parse_and_lower_sexpr("ALTER VIEW db.v")
            .expect_err("ALTER VIEW falls into ALTER .. unsupported arm");
        assert_eq!(view_err.message, "other ALTER statements");

        let schema_err = parse_and_lower_sexpr("ALTER SCHEMA s")
            .expect_err("ALTER SCHEMA falls into ALTER .. unsupported arm");
        assert_eq!(schema_err.message, "other ALTER statements");
    }

    #[test]
    fn preserves_base_span_in_product_and_sum_attr_updates() {
        let bump = Bump::new();
        let ctx = WitnessCtx { bump: &bump };
        let sql = "SELECT (1)";
        let file = Arena::with(|parse_arena| {
            let lexer =
                MiniSqlLexer::<_, CommonTokenFactory>::new(parse_arena, InputStream::new(sql));
            let tokens = CommonTokenStream::new(lexer);
            let mut parser = MiniSqlParser::new(parse_arena, tokens);
            let root = parser.root().expect("parses");
            lower_root(&ctx, root).map(|f| f.to_owned())
        })
        .expect("lowers");
        let owned::Stmt::QueryStmt(qs) = &file.statements[0] else {
            panic!("expected QueryStmt");
        };
        let owned::QueryBody::Select(sel) = qs.body.as_ref() else {
            panic!("expected Select");
        };
        let owned::Expr::IntLit(lit) = &sel.projection[0] else {
            panic!("expected IntLit");
        };
        assert_eq!(lit.value, 1);
        assert_eq!(lit.span, Span { start: 8, end: 9 });
    }

    #[test]
    fn lowers_structured_repetitions_rule_unions_and_disjoint_choices() {
        let bump = Bump::new();
        let ctx = WitnessCtx { bump: &bump };
        let sql = "by, foo TAG t1, 42, all TAG t2, 7";
        let exprs = Arena::with(|parse_arena| {
            let lexer =
                MiniSqlLexer::<_, CommonTokenFactory>::new(parse_arena, InputStream::new(sql));
            let tokens = CommonTokenStream::new(lexer);
            let mut parser = MiniSqlParser::new(parse_arena, tokens);
            let root = parser.tagged_items().expect("tagged_items parses");
            lower_tagged_items(&ctx, root).map(|v| {
                v.into_iter()
                    .map(|e| e.to_owned().to_sexpr())
                    .collect::<Vec<_>>()
            })
        })
        .expect("tagged_items lowers");
        assert_eq!(
            exprs,
            vec![
                "(Ident (name \"by\"))",
                "(Ident (name \"foo\"))",
                "(Ident (name \"t1\"))",
                "(IntLit (value 42))",
                "(Ident (name \"all\"))",
                "(Ident (name \"t2\"))",
                "(IntLit (value 7))",
            ]
        );
    }
}
