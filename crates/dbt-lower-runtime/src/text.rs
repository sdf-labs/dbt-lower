//! Zero-heap-allocation (`Cow<'i, str>`) lexical helpers and integer token parsers.

use std::borrow::Cow;

use bumpalo::Bump;
use dbt_antlr_runtime::token::{CommonToken, Token};
use dbt_asdl::Identifier;

use crate::error::LowerError;

/// Strips surrounding `"..."` (unescaping `""`) or `` `...` `` without heap allocation on the fast path.
#[must_use]
pub fn unquote_ident_cow(text: &str) -> Cow<'_, str> {
    let bytes = text.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"' {
        let inner = &text[1..text.len() - 1];
        if inner.contains("\"\"") {
            Cow::Owned(inner.replace("\"\"", "\""))
        } else {
            Cow::Borrowed(inner)
        }
    } else if bytes.len() >= 2 && bytes[0] == b'`' && bytes[bytes.len() - 1] == b'`' {
        Cow::Borrowed(&text[1..text.len() - 1])
    } else {
        Cow::Borrowed(text)
    }
}

/// Unquotes an identifier token and interns it as a `dbt_asdl::Identifier`.
#[must_use]
pub fn unquote_ident(text: &str) -> Identifier {
    let cow = unquote_ident_cow(text);
    Identifier::from(cow.as_ref())
}

/// Unquotes an identifier token and allocates it into `bump`.
#[must_use]
pub fn unquote_ident_in<'a>(bump: &'a Bump, text: &str) -> &'a str {
    let cow = unquote_ident_cow(text);
    bump.alloc_str(cow.as_ref())
}

/// Unquotes `"..."` preserving case, or folds unquoted identifiers to ASCII lowercase.
#[must_use]
pub fn unquote_ident_lower_unquoted(text: &str) -> Identifier {
    let bytes = text.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'"' && bytes[bytes.len() - 1] == b'"' {
        let inner = &text[1..text.len() - 1];
        if inner.contains("\"\"") {
            Identifier::from(inner.replace("\"\"", "\"").as_str())
        } else {
            Identifier::from(inner)
        }
    } else {
        lower_ident(text)
    }
}

/// Returns `text` borrowed when already ASCII-lowercase, or allocates a lowercased `String`.
#[must_use]
pub fn to_ascii_lowercase_cow(text: &str) -> Cow<'_, str> {
    if text.bytes().any(|b| b.is_ascii_uppercase()) {
        Cow::Owned(text.to_ascii_lowercase())
    } else {
        Cow::Borrowed(text)
    }
}

/// Folds `text` to ASCII lowercase without heap allocation when already lowercase, returning an [`Identifier`].
#[must_use]
pub fn lower_ident(text: &str) -> Identifier {
    let cow = to_ascii_lowercase_cow(text);
    Identifier::from(cow.as_ref())
}

/// Folds `text` to ASCII lowercase and allocates the result into `bump`.
#[must_use]
pub fn lower_str_in<'a>(bump: &'a Bump, text: &str) -> &'a str {
    let cow = to_ascii_lowercase_cow(text);
    bump.alloc_str(cow.as_ref())
}

/// Decodes a SQL single-quoted string literal (`'...'` with `''` and `\n`/`\t`/`\\`/`\'` escapes),
/// borrowing directly from `raw` when no escape sequences appear.
pub fn decode_single_quoted_string<S>(raw: &str, span: S) -> Result<Cow<'_, str>, LowerError<S>> {
    let body = raw
        .strip_prefix('\'')
        .and_then(|b| b.strip_suffix('\''))
        .ok_or_else(|| LowerError::new("string: malformed quoting", span))?;
    if !body.as_bytes().iter().any(|&b| b == b'\'' || b == b'\\') {
        return Ok(Cow::Borrowed(body));
    }
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c == '\'' {
            chars.next();
            out.push('\'');
            continue;
        }
        if c != '\\' {
            out.push(c);
            continue;
        }
        let Some(e) = chars.next() else {
            out.push('\\');
            break;
        };
        match e {
            'b' => out.push('\x08'),
            'f' => out.push('\x0c'),
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '0' => out.push('\0'),
            '\\' => out.push('\\'),
            '\'' => out.push('\''),
            '"' => out.push('"'),
            other => out.push(other),
        }
    }
    Ok(Cow::Owned(out))
}

/// Decodes a single-quoted SQL string literal directly into `bump`.
pub fn decode_single_quoted_in<'a, S>(
    bump: &'a Bump,
    raw: &str,
    span: S,
) -> Result<&'a str, LowerError<S>> {
    let cow = decode_single_quoted_string(raw, span)?;
    Ok(bump.alloc_str(cow.as_ref()))
}

/// Decodes either a `$$...$$` dollar-quoted or `'...'` single-quoted SQL string directly into `bump`.
pub fn decode_dollar_or_single_quoted_in<'a, S>(
    bump: &'a Bump,
    raw: &str,
    span: S,
) -> Result<&'a str, LowerError<S>> {
    if raw.starts_with("$$") && raw.ends_with("$$") && raw.len() >= 4 {
        return Ok(bump.alloc_str(&raw[2..raw.len() - 2]));
    }
    decode_single_quoted_in(bump, raw, span)
}

/// Normalizes a numeric literal string into canonical decimal form without heap allocation
/// when `text` is already a canonical signed or unsigned integer.
#[must_use]
pub fn canonical_number(text: &str) -> Cow<'_, str> {
    let rest = text.strip_prefix('-').unwrap_or(text);
    if is_canonical_u64_digits(rest) {
        return Cow::Borrowed(text);
    }
    if let Some(neg_rest) = text.strip_prefix('-') {
        return Cow::Owned(format!("-{}", canonical_number(neg_rest)));
    }
    let digits = text.strip_prefix('+').unwrap_or(text);
    if let Ok(v) = digits.parse::<u64>() {
        return Cow::Owned(v.to_string());
    }
    if let Ok(v) = digits.parse::<i64>() {
        return Cow::Owned(v.to_string());
    }
    if let Ok(v) = text.parse::<f64>() {
        let rendered = format!("{v}");
        return if rendered.contains('.') {
            Cow::Owned(rendered)
        } else {
            Cow::Owned(format!("{rendered}.0"))
        };
    }
    Cow::Borrowed(text)
}

fn is_canonical_u64_digits(s: &str) -> bool {
    if s == "0" {
        return true;
    }
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && bytes[0] != b'0'
        && bytes.iter().all(u8::is_ascii_digit)
        && s.parse::<u64>().is_ok()
}

/// Normalizes a numeric literal string and allocates it into `bump`.
#[must_use]
pub fn canonical_number_in<'a>(bump: &'a Bump, text: &str) -> &'a str {
    let cow = canonical_number(text);
    bump.alloc_str(cow.as_ref())
}

/// Parses an `i32` literal text, attaching `span` to any [`LowerError`].
pub fn parse_i32<S>(text: &str, span: S) -> Result<i32, LowerError<S>> {
    text.parse::<i32>()
        .map_err(|e| LowerError::new(format!("invalid int: {e}"), span))
}

/// Parses an `i64` literal text, attaching `span` to any [`LowerError`].
pub fn parse_i64<S>(text: &str, span: S) -> Result<i64, LowerError<S>> {
    text.parse::<i64>()
        .map_err(|e| LowerError::new(format!("invalid long: {e}"), span))
}

/// Best-effort optional `i32` parse from optional token text.
#[must_use]
pub fn parse_opt_i32(text: Option<&str>) -> Option<i32> {
    text.and_then(|t| t.parse::<i32>().ok())
}

/// Best-effort optional `u8` parse from optional token text.
#[must_use]
pub fn parse_opt_u8(text: Option<&str>) -> Option<u8> {
    text.and_then(|t| t.parse::<u8>().ok())
}

/// Parses an `i32` directly from a `dbt-antlr-runtime` lexer token.
pub fn parse_i32_token<'i, S>(tok: &CommonToken<'i>, span: S) -> Result<i32, LowerError<S>> {
    parse_i32(tok.get_text(), span)
}

/// Parses an `i64` directly from a `dbt-antlr-runtime` lexer token.
pub fn parse_i64_token<'i, S>(tok: &CommonToken<'i>, span: S) -> Result<i64, LowerError<S>> {
    parse_i64(tok.get_text(), span)
}

/// Best-effort optional `i32` parse directly from an optional `dbt-antlr-runtime` token.
#[must_use]
pub fn parse_opt_i32_token<'i>(tok: Option<&CommonToken<'i>>) -> Option<i32> {
    parse_opt_i32(tok.map(Token::get_text))
}

/// Best-effort optional `u8` parse directly from an optional `dbt-antlr-runtime` token.
#[must_use]
pub fn parse_opt_u8_token<'i>(tok: Option<&CommonToken<'i>>) -> Option<u8> {
    parse_opt_u8(tok.map(Token::get_text))
}
