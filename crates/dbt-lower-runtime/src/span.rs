//! Byte-offset and multi-line `(lineno, col_offset, index)` span extractors.

use dbt_antlr_runtime::parser_rule_context::ParserRuleContext;
use dbt_antlr_runtime::token::{CommonToken, Token};

/// 1-based line, 0-based column, and 0-based byte/char index location.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LineColLoc {
    /// 1-based line number.
    pub lineno: i32,
    /// 0-based character column offset within the line.
    pub col_offset: i32,
    /// 0-based stream index.
    pub index: i64,
}

/// Converts an inclusive ANTLR token stop index in UTF-8 `src` to an exclusive byte offset.
#[must_use]
pub fn exclusive_end_byte(src: &str, stop_index: isize) -> usize {
    if stop_index < 0 {
        return 0;
    }
    let idx = stop_index as usize;
    if idx >= src.len() {
        return src.len();
    }
    let ch_len = src[idx..].chars().next().map_or(1, char::len_utf8);
    (idx + ch_len).min(src.len())
}

/// Computes an exclusive `(start, end)` byte range from raw ANTLR token start/stop indices.
#[must_use]
pub fn byte_span_indices(start_index: isize, stop_index: isize) -> (i32, i32) {
    let start = start_index.max(0) as i32;
    let end = (stop_index + 1).max(start as isize) as i32;
    (start, end)
}

/// Computes a UTF-8-aware exclusive `(start, end)` byte range from raw ANTLR indices.
#[must_use]
pub fn byte_span_utf8(src: &str, start_index: isize, stop_index: isize) -> (i32, i32) {
    let start = start_index.max(0) as i32;
    let end = (exclusive_end_byte(src, stop_index) as i32).max(start);
    (start, end)
}

/// Builds a [`LineColLoc`] for the start of a token from its ANTLR coordinates.
#[must_use]
pub fn start_line_col(line: u32, char_pos: i32, start_index: isize) -> LineColLoc {
    LineColLoc {
        lineno: line as i32,
        col_offset: char_pos,
        index: start_index as i64,
    }
}

/// Builds an inclusive [`LineColLoc`] for the last character of a possibly multi-line token.
#[must_use]
pub fn end_line_col(line: u32, char_pos: i32, start_index: isize, text: &str) -> LineColLoc {
    let mut lineno = line as i32;
    let mut col = char_pos;
    let mut prev_newline = false;
    for (i, c) in text.chars().enumerate() {
        if i > 0 {
            if prev_newline {
                lineno += 1;
                col = 0;
            } else {
                col += 1;
            }
        }
        prev_newline = c == '\n';
    }
    LineColLoc {
        lineno,
        col_offset: col,
        index: start_index as i64 + text.len() as i64 - 1,
    }
}

/// Computes `(start, end)` byte indices for a `dbt-antlr-runtime` parser rule context.
#[must_use]
pub fn node_byte_span<'i: 'p, 'p>(node: &'p dyn ParserRuleContext<'i, 'p>) -> (i32, i32) {
    byte_span_indices(node.start().get_start_index(), node.stop().get_stop_index())
}

/// Computes `(start, end)` byte indices for a `dbt-antlr-runtime` lexer token.
#[must_use]
pub fn token_byte_span<'i>(tok: &CommonToken<'i>) -> (i32, i32) {
    byte_span_indices(tok.get_start_index(), tok.get_stop_index())
}

/// Computes UTF-8-aware `(start, end)` byte indices for a parser rule context.
#[must_use]
pub fn node_byte_span_utf8<'i: 'p, 'p>(
    src: &str,
    node: &'p dyn ParserRuleContext<'i, 'p>,
) -> (i32, i32) {
    byte_span_utf8(
        src,
        node.start().get_start_index(),
        node.stop().get_stop_index(),
    )
}

/// Computes UTF-8-aware `(start, end)` byte indices for a lexer token.
#[must_use]
pub fn token_byte_span_utf8<'i>(src: &str, tok: &CommonToken<'i>) -> (i32, i32) {
    byte_span_utf8(src, tok.get_start_index(), tok.get_stop_index())
}

/// Computes `(start, end)` multi-line [`LineColLoc`] coordinates for a parser rule context.
#[must_use]
pub fn node_line_col_span<'i: 'p, 'p>(
    node: &'p dyn ParserRuleContext<'i, 'p>,
) -> (LineColLoc, LineColLoc) {
    let start_tok = node.start();
    let stop_tok = node.stop();
    (
        start_line_col(
            start_tok.get_line(),
            start_tok.get_char_position_in_line(),
            start_tok.get_start_index(),
        ),
        end_line_col(
            stop_tok.get_line(),
            stop_tok.get_char_position_in_line(),
            stop_tok.get_start_index(),
            stop_tok.get_text(),
        ),
    )
}

/// Computes `(start, end)` multi-line [`LineColLoc`] coordinates for a single lexer token.
#[must_use]
pub fn token_line_col_span<'i>(tok: &CommonToken<'i>) -> (LineColLoc, LineColLoc) {
    (
        start_line_col(
            tok.get_line(),
            tok.get_char_position_in_line(),
            tok.get_start_index(),
        ),
        end_line_col(
            tok.get_line(),
            tok.get_char_position_in_line(),
            tok.get_start_index(),
            tok.get_text(),
        ),
    )
}
