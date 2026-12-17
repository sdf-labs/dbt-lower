lexer grammar MiniSqlLexer;

options {
    caseInsensitive = true;
}

SELECT     : 'SELECT';
FROM       : 'FROM';
WHERE      : 'WHERE';
UNION      : 'UNION';
EXCEPT     : 'EXCEPT';
ALL        : 'ALL';
DISTINCT   : 'DISTINCT';
BY         : 'BY';
NAME       : 'NAME';
CREATE     : 'CREATE';
OR         : 'OR';
REPLACE    : 'REPLACE';
TEMP       : 'TEMP';
TABLE      : 'TABLE';
IF         : 'IF';
NOT        : 'NOT';
EXISTS     : 'EXISTS';
DROP       : 'DROP';
NULL       : 'NULL';
IS         : 'IS';
BETWEEN    : 'BETWEEN';
AND        : 'AND';
CONSTRAINT : 'CONSTRAINT';
PRIMARY    : 'PRIMARY';
KEY        : 'KEY';
TAG        : 'TAG';
GRANT      : 'GRANT';
ALTER      : 'ALTER';
VIEW       : 'VIEW';
SCHEMA     : 'SCHEMA';
RENAME     : 'RENAME';
GROUP      : 'GROUP';
DOT        : '.';

LPAREN     : '(';
RPAREN     : ')';
COMMA      : ',';
SEMI       : ';';
PLUS       : '+';
MINUS      : '-';
STAR       : '*';
EQ         : '=';
NE         : '!=';
LT         : '<';
GT         : '>';

JINJA_VAR  : '{{' ~[{}]* '}}';
INT_LIT    : [0-9]+;
STR        : '\'' (~['\\] | '\\' .)* '\'';
ID         : [a-zA-Z_][a-zA-Z0-9_]*;
QUOTED_ID  : '"' (~'"')* '"';

WS         : [ \t\r\n]+ -> skip;
