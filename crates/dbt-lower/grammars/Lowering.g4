grammar Lowering;

// ============================================================================
// Parser rules
// ============================================================================

spec
    : LOWERING name=ident FROM grammar_path=STRING TO asdl_module=ident IN asdl_path=STRING
      LBRACE decl* RBRACE EOF
    ;

decl
    : pa=produces_attr? EXTERN FN name=ident LPAREN param_list? RPAREN ARROW ret=type_ref SEMI
      #ExternFnDecl
    | FN name=ident LPAREN param_list? RPAREN ARROW ret=type_ref EQ body=expr SEMI
      #LocalFnDecl
    | pa=produces_attr? rule_mod* EXTERN RULE name=ident LPAREN ctx_param=ident (COMMA param)* COMMA? RPAREN
      ARROW ret=type_ref SEMI
      #ExternRuleDecl
    | rule_mod* UNWRAP RULE target=unwrap_target ARROW ret=type_ref SEMI
      #UnwrapRuleDecl
    | rule_mod* RULE target=unwrap_target rule_params? rule_tail
      #RuleDecl
    ;

produces_attr
    : HASH LBRACKET PRODUCES LPAREN items=produces_item_list? RPAREN RBRACKET
    ;

produces_item_list
    : first=produces_item (COMMA rest+=produces_item)* COMMA?
    ;

produces_item
    : type_name=ident COLON_COLON STAR LPAREN fields=produces_field_list RPAREN
      #ProducesWildcardFields
    | type_name=ident COLON_COLON ctor=ident fields=produces_fields?
      #ProducesQualifiedCtor
    | name=ident fields=produces_fields?
      #ProducesUnqualifiedCtor
    ;

produces_fields
    : LPAREN list=produces_field_list? RPAREN
    ;

produces_field_list
    : first=ident (COMMA rest+=ident)* COMMA?
    ;

rule_mod
    : ENTRY   #ModEntry
    | DEFAULT #ModDefault
    ;

unwrap_target
    : ident                                           #UnwrapSingle
    | LPAREN ident (PIPE ident)* RPAREN               #UnwrapGroup
    ;

rule_params
    : LPAREN param (COMMA param)* COMMA? RPAREN
    ;

param_list
    : param (COMMA param)* COMMA?
    ;

param
    : name=ident COLON ty=type_ref
    ;

rule_tail
    : LPAREN ebnf_seq? RPAREN ARROW ret=type_ref EQ body=expr SEMI
      #InlineRuleTail
    | ARROW ret=type_ref LBRACE (rule_arm (COMMA rule_arm)* COMMA?)? RBRACE
      #ArmsRuleTail
    | ARROW ret=type_ref EQ TOKEN_MAP LBRACE (token_map_arm (COMMA token_map_arm)* COMMA?)? RBRACE SEMI
      #TokenMapRuleTail
    | ARROW ret=type_ref EQ body=expr SEMI
      #BareInlineRuleTail
    ;

rule_arm
    : rule_arm_pat (PIPE rule_arm_pat)* FAT_ARROW body=expr
    ;

rule_arm_pat
    : HASH alt_label=ident (LPAREN ebnf_seq? RPAREN)?   #LabeledRuleArmPat
    | pattern=ebnf_seq                                  #UnlabeledRuleArmPat
    ;

token_map_arm
    : token_pat (PIPE token_pat)* FAT_ARROW body=expr
    ;

token_pat
    : name=ident AT UNDERSCORE   #BindAnyTokenPat
    | UNDERSCORE                 #AnyTokenPat
    | name=ident                 #NamedTokenPat
    ;

// ============================================================================
// Type references
// ============================================================================

type_ref
    : atom=type_atom quant=(QUEST | STAR | PLUS)?
    ;

type_atom
    : RESULT LT inner=type_ref GT                                   #ResultTypeAtom
    | AT rule_name=ident                                            #CstTypeAtom
    | LPAREN (type_ref (COMMA type_ref)* COMMA?)? RPAREN            #TupleTypeAtom
    | name=ident                                                    #NamedTypeAtom
    ;

// ============================================================================
// EBNF patterns (LHS of lowering rules and CST match arms)
// ============================================================================

ebnf_seq
    : ebnf_elem+
    ;

ebnf_elem
    : ((binding=ident | discard=UNDERSCORE) op=(EQ | PLUS_EQ | AT))? atom=ebnf_atom quant=(QUEST | STAR | PLUS)?
    ;

ebnf_atom
    : TILDE inner=ebnf_atom                                         #EbnfNegateAtom
    | LPAREN (ebnf_alt (PIPE ebnf_alt)*)? RPAREN                    #EbnfGroupAtom
    | UNDERSCORE                                                    #EbnfWildcardAtom
    | DOT_DOT                                                       #EbnfRestAtom
    | name=ident                                                    #EbnfIdentAtom
    ;

ebnf_alt
    : ebnf_elem*
    ;

// ============================================================================
// Expressions
// ============================================================================

expr
    : PIPE typed_closure_param (COMMA typed_closure_param)* COMMA? PIPE body=expr  #ClosureExpr
    | coalesce_expr                                                     #CoalesceExprWrap
    ;

coalesce_expr
    : or_expr (QUEST_QUEST coalesce_expr)?
    ;

or_expr
    : and_expr (OR_OR and_expr)*
    ;

and_expr
    : eq_expr (AND_AND eq_expr)*
    ;

eq_expr
    : concat_expr ((EQ_EQ | BANG_EQ) concat_expr)*
    ;

concat_expr
    : unary_expr (PLUS_PLUS unary_expr)*
    ;

unary_expr
    : BANG unary_expr                                                   #NotExpr
    | postfix_expr                                                      #PostfixExprWrap
    ;

postfix_expr
    : primary_expr postfix_op*
    ;

postfix_op
    : DOT method=ident LPAREN arg_list? RPAREN   #MethodCallOp
    | DOT field=ident                            #FieldAccessOp
    | DOT index=INT                              #TupleIndexOp
    ;

primary_expr
    : MATCH scrutinee=cond_expr LBRACE (match_arm (COMMA match_arm)* COMMA?)? RBRACE
      #MatchExpr
    | if_expr
      #IfExpr
    | LOWER LPAREN target=expr RPAREN
      #ImplicitLowerExpr
    | LOWER rule_name=ident LPAREN target=expr (COMMA named_arg)* COMMA? RPAREN
      #ExplicitLowerExpr
    | UNSUPPORTED BANG LPAREN arg_list? RPAREN
      #UnsupportedExpr
    | MATCHES BANG LPAREN scrutinee=expr COMMA pat=match_pat RPAREN
      #MatchesExpr
    | AT SPAN_KW
      #CurrentSpanExpr
    | TRUE
      #TrueExpr
    | FALSE
      #FalseExpr
    | INT
      #IntExpr
    | STRING
      #StrExpr
    | LBRACKET arg_list? RBRACKET
      #ListExpr
    | LPAREN (expr (COMMA expr)* COMMA?)? RPAREN
      #ParenOrTupleExpr
    | LBRACE block_body RBRACE
      #BlockExpr
    | ctor=expr_ident LBRACE field_init_list? RBRACE
      #StructLitExpr
    | callee=expr_ident LPAREN arg_list? RPAREN
      #CallExpr
    | name=expr_ident
      #VarExpr
    ;

if_expr
    : IF cond=cond_expr LBRACE then_body=block_body RBRACE ELSE (else_if=if_expr | LBRACE else_body=block_body RBRACE)
    ;

// Scrutinee/condition expressions disallow top-level StructLit so `match op { ... }`
// and `if cond { ... }` never confuse `{` with a struct literal.
cond_expr
    : cond_or_expr (QUEST_QUEST cond_expr)?
    ;

cond_or_expr
    : cond_and_expr (OR_OR cond_and_expr)*
    ;

cond_and_expr
    : cond_eq_expr (AND_AND cond_eq_expr)*
    ;

cond_eq_expr
    : cond_concat_expr ((EQ_EQ | BANG_EQ) cond_concat_expr)*
    ;

cond_concat_expr
    : cond_unary_expr (PLUS_PLUS cond_unary_expr)*
    ;

cond_unary_expr
    : BANG cond_unary_expr                                              #CondNotExpr
    | cond_postfix_expr                                                 #CondPostfixWrap
    ;

cond_postfix_expr
    : cond_primary_expr postfix_op*
    ;

cond_primary_expr
    : LOWER LPAREN target=expr RPAREN                                   #CondImplicitLower
    | LOWER rule_name=ident LPAREN target=expr (COMMA named_arg)* COMMA? RPAREN  #CondExplicitLower
    | UNSUPPORTED BANG LPAREN arg_list? RPAREN                          #CondUnsupported
    | MATCHES BANG LPAREN scrutinee=expr COMMA pat=match_pat RPAREN     #CondMatches
    | AT SPAN_KW                                                        #CondCurrentSpan
    | TRUE                                                              #CondTrue
    | FALSE                                                             #CondFalse
    | INT                                                               #CondInt
    | STRING                                                            #CondStr
    | LBRACKET arg_list? RBRACKET                                       #CondList
    | LPAREN (expr (COMMA expr)* COMMA?)? RPAREN                        #CondParenOrTuple
    | callee=expr_ident LPAREN arg_list? RPAREN                         #CondCall
    | name=expr_ident                                                   #CondVar
    ;

block_body
    : let_stmt* tail=expr
    ;

let_stmt
    : LET pat=closure_param (COLON ty=type_ref)? EQ value=expr SEMI
    ;

arg_list
    : expr (COMMA expr)* COMMA?
    ;

named_arg
    : name=ident EQ value=expr
    ;

field_init_list
    : DOT_DOT rest_base=expr COMMA?                                         #FieldInitOnlyBase
    | field_init (COMMA field_init)* (COMMA DOT_DOT rest_base=expr)? COMMA? #FieldInitEntries
    ;

field_init
    : name=ident COLON value=expr   #ExplicitFieldInit
    | name=ident                    #ShorthandFieldInit
    ;

typed_closure_param
    : pat=closure_param (COLON ty=type_ref)?
    ;
closure_param
    : UNDERSCORE                                                        #ClosureParamWildcard
    | LPAREN closure_param (COMMA closure_param)* COMMA? RPAREN         #ClosureParamTuple
    | name=ident                                                        #ClosureParamIdent
    ;

// ============================================================================
// Match arms and patterns (value, AST, and CST EBNF patterns)
// ============================================================================

match_arm
    : match_pat_atom (PIPE match_pat_atom)* FAT_ARROW body=expr
    ;

match_pat
    : match_pat_atom (PIPE match_pat_atom)*
    ;

match_pat_atom
    : HASH alt_label=ident (LPAREN ebnf_seq? RPAREN)?                   #PatLabeledCst
    | SOME LPAREN inner=match_pat RPAREN                                #PatSome
    | ctor=ident LBRACE field_pat_list? RBRACE                          #PatStruct
    | LBRACKET (match_pat (COMMA match_pat)* COMMA?)? RBRACKET          #PatList
    | LPAREN match_pat COMMA (match_pat (COMMA match_pat)* COMMA?)? RPAREN  #PatTuple
    | TRUE                                                              #PatTrue
    | FALSE                                                             #PatFalse
    | INT                                                               #PatInt
    | STRING                                                            #PatStr
    | ebnf_seq                                                          #PatEbnfOrAtom
    ;

field_pat_list
    : DOT_DOT                                                           #FieldPatOnlyRest
    | field_pat (COMMA field_pat)* (COMMA DOT_DOT)? COMMA?              #FieldPatEntries
    ;

field_pat
    : name=ident COLON pat=match_pat                                    #ExplicitFieldPat
    | name=ident                                                        #ShorthandFieldPat
    ;

// ============================================================================
// Contextual identifiers
// ============================================================================

// All keywords remain valid as rule names, field names, param names, type names,
// and EBNF element names without escaping.
ident
    : expr_ident
    | MATCH
    | LOWER
    | LET
    | IF
    | ELSE
    | TRUE
    | FALSE
    ;

// Identifiers valid as bare variables / callees / constructors in expressions.
expr_ident
    : ID
    | LOWERING
    | FROM
    | TO
    | IN
    | EXTERN
    | FN
    | RULE
    | ENTRY
    | DEFAULT
    | UNWRAP
    | TOKEN_MAP
    | UNSUPPORTED
    | MATCHES
    | SOME
    | RESULT
    | SPAN_KW
    | PRODUCES
    ;

// ============================================================================
// Lexer rules
// ============================================================================

LOWERING    : 'lowering' ;
FROM        : 'from' ;
TO          : 'to' ;
IN          : 'in' ;
EXTERN      : 'extern' ;
FN          : 'fn' ;
RULE        : 'rule' ;
ENTRY       : 'entry' ;
DEFAULT     : 'default' ;
UNWRAP      : 'unwrap' ;
TOKEN_MAP   : 'token_map' ;
LOWER       : 'lower' ;
MATCH       : 'match' ;
LET         : 'let' ;
IF          : 'if' ;
ELSE        : 'else' ;
TRUE        : 'true' ;
FALSE       : 'false' ;
UNSUPPORTED : 'unsupported' ;
MATCHES     : 'matches' ;
SOME        : 'Some' ;
RESULT      : 'Result' ;
SPAN_KW     : 'span' ;
PRODUCES    : 'produces' ;

ARROW       : '->' ;
FAT_ARROW   : '=>' ;
PLUS_EQ     : '+=' ;
PLUS_PLUS   : '++' ;
OR_OR       : '||' ;
AND_AND     : '&&' ;
EQ_EQ       : '==' ;
BANG_EQ     : '!=' ;
DOT_DOT     : '..' ;
QUEST_QUEST : '??' ;
COLON_COLON : '::' ;

LBRACE      : '{' ;
RBRACE      : '}' ;
LPAREN      : '(' ;
RPAREN      : ')' ;
LBRACKET    : '[' ;
RBRACKET    : ']' ;
LT          : '<' ;
GT          : '>' ;
COMMA       : ',' ;
SEMI        : ';' ;
COLON       : ':' ;
DOT         : '.' ;
EQ          : '=' ;
PIPE        : '|' ;
AT          : '@' ;
HASH        : '#' ;
TILDE       : '~' ;
QUEST       : '?' ;
STAR        : '*' ;
PLUS        : '+' ;
BANG        : '!' ;
UNDERSCORE  : '_' ;

STRING      : '"' ( '\\' . | ~["\\\r\n] )* '"' ;
INT         : [0-9]+ ;
ID          : [a-zA-Z_][a-zA-Z0-9_]* ;

LINE_COMMENT  : '//' ~[\r\n]* -> skip ;
BLOCK_COMMENT : '/*' .*? '*/' -> skip ;
WS            : [ \t\r\n]+ -> skip ;
