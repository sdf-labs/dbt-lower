lexer grammar SnowflakeSketchLexer;

options {
    caseInsensitive = true;
}

SELECT : 'SELECT';
CREATE : 'CREATE';
TABLE  : 'TABLE';
LPAREN : '(';
RPAREN : ')';
COMMA  : ',';
SEMI   : ';';

INT_LIT : [0-9]+;
ID      : [a-zA-Z_][a-zA-Z0-9_]*;

WS      : [ \t\r\n]+ -> skip;
