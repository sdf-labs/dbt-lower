parser grammar SnowflakeSketchParser;

options {
    tokenVocab = SnowflakeSketchLexer;
}

root
    : stmt SEMI EOF
    ;

stmt
    : SELECT id_
    | CREATE TABLE id_
    ;

id_
    : ID
    ;
