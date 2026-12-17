parser grammar MiniSqlParser;

options {
    tokenVocab = MiniSqlLexer;
}

root
    : stmt (SEMI+ stmt)* SEMI* EOF
    ;

stmt
    : query_stmt
    | create_table_stmt
    | drop_stmt
    | grant_stmt
    | alter_stmt
    ;

query_stmt
    : set_expr
    ;

set_expr
    : select_core (set_op select_core)*
    ;

set_op
    : UNION (ALL | DISTINCT)? (BY NAME)?
    | EXCEPT ALL?
    ;

select_core
    : SELECT expr (COMMA expr)* (FROM id_)? (WHERE expr)?
    ;

create_table_stmt
    : CREATE (OR REPLACE)? TEMP? TABLE if_not_exists? id_ if_not_exists?
      LPAREN table_elem (COMMA table_elem)* RPAREN
      (TAG id_)? (TAG INT_LIT)?
    ;

if_not_exists
    : IF NOT EXISTS
    ;

table_elem
    : id_ id_ (NOT NULL)?
    | CONSTRAINT id_ PRIMARY KEY LPAREN id_ RPAREN
    ;

drop_stmt
    : DROP TABLE if_exists? id_
    ;

if_exists
    : IF EXISTS
    ;

grant_stmt
    : GRANT ~(SEMI | EOF)+
    ;

object_name
    : id_ (DOT id_)*
    ;

group_by_clause
    : GROUP BY ALL
    | GROUP BY expr (COMMA expr)*
    ;

alter_stmt
    : ALTER TABLE object_name RENAME id_ group_by_clause?
    | ALTER VIEW object_name
    | ALTER SCHEMA id_
    ;

expr
    : add_expr pred_suffix*
    ;

pred_suffix
    : comp_op add_expr
    | IS NOT? NULL
    | NOT? BETWEEN add_expr AND add_expr
    ;

comp_op
    : EQ
    | NE
    | LT
    | GT
    ;

add_expr
    : primary_expr
    | add_expr (PLUS | MINUS) add_expr
    ;

primary_expr
    : literal
    | id_
    | LPAREN paren_body RPAREN
    ;

paren_body
    : select_core
    | expr (COMMA expr)*
    ;

literal
    : INT_LIT   #IntLit
    | STR       #StrLit
    | NULL      #NullLit
    ;

id_
    : ID
    | QUOTED_ID
    | JINJA_VAR
    | NAME
    | KEY
    | TAG
    ;

alias_word
    : BY
    | ALL
    ;

tagged_items
    : (id_ | alias_word) (COMMA (id_ | alias_word | INT_LIT) (TAG id_)?)* EOF
    ;
