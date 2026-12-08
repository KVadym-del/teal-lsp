//! Tokenizer for Teal (a superset of Lua 5.4 syntax).

use super::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Ident,
    Keyword,
    Integer,
    Float,
    String,
    /// Punctuation / operators.
    Op,
    Error,
    Eof,
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    /// True when a newline separates this token from the previous one.
    pub newline_before: bool,
}

#[derive(Clone, Debug)]
pub struct Comment {
    pub span: Span,
    pub text: String,
}

pub struct LexResult {
    pub tokens: Vec<Token>,
    pub comments: Vec<Comment>,
    pub errors: Vec<(Span, String)>,
}

pub const KEYWORDS: &[&str] = &[
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in",
    "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
];

pub fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

const SYMBOLS: &[&str] = &[
    "...", "..", "::", "==", "~=", "<=", ">=", "<<", ">>", "//", ".", ":", "<", ">", "=", "+", "-",
    "*", "/", "%", "^", "#", "&", "~", "|", "(", ")", "{", "}", "[", "]", ";", ",", "?",
];

pub fn lex(src: &str) -> LexResult {
    let b = src.as_bytes();
    let mut i = 0usize;
    let mut tokens = Vec::new();
    let mut comments = Vec::new();
    let mut errors = Vec::new();
    let mut newline = true;

    // shebang
    if b.starts_with(b"#!") {
        while i < b.len() && b[i] != b'\n' {
            i += 1;
        }
    }

    while i < b.len() {
        let c = b[i];
        if c == b'\n' {
            newline = true;
            i += 1;
            continue;
        }
        if c == b' ' || c == b'\t' || c == b'\r' || c == 0x0b || c == 0x0c {
            i += 1;
            continue;
        }
        let start = i;
        // comments
        if c == b'-' && b.get(i + 1) == Some(&b'-') {
            i += 2;
            if b.get(i) == Some(&b'[') {
                if let Some(level) = long_bracket_level(b, i) {
                    match find_long_close(b, i + level + 2, level) {
                        Some(end) => i = end,
                        None => {
                            errors.push((
                                Span::new(start, b.len()),
                                "unfinished long comment".into(),
                            ));
                            i = b.len();
                        }
                    }
                    comments.push(Comment {
                        span: Span::new(start, i),
                        text: src[start..i].to_string(),
                    });
                    continue;
                }
            }
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            comments.push(Comment {
                span: Span::new(start, i),
                text: src[start..i].to_string(),
            });
            continue;
        }
        let kind;
        if c.is_ascii_alphabetic() || c == b'_' || c >= 0x80 {
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] >= 0x80) {
                i += 1;
            }
            kind = if is_keyword(&src[start..i]) {
                TokenKind::Keyword
            } else {
                TokenKind::Ident
            };
        } else if c.is_ascii_digit()
            || (c == b'.' && b.get(i + 1).is_some_and(|d| d.is_ascii_digit()))
        {
            let (end, is_float, ok) = lex_number(b, i);
            i = end;
            kind = if !ok {
                errors.push((Span::new(start, i), "malformed number".into()));
                TokenKind::Error
            } else if is_float {
                TokenKind::Float
            } else {
                TokenKind::Integer
            };
        } else if c == b'"' || c == b'\'' {
            i += 1;
            let mut closed = false;
            while i < b.len() {
                let d = b[i];
                if d == b'\\' {
                    i += 2;
                    continue;
                }
                if d == b'\n' {
                    break;
                }
                i += 1;
                if d == c {
                    closed = true;
                    break;
                }
            }
            i = i.min(b.len());
            if closed {
                kind = TokenKind::String;
            } else {
                errors.push((Span::new(start, i), "unfinished string".into()));
                kind = TokenKind::Error;
            }
        } else if c == b'[' && long_bracket_level(b, i).is_some() {
            let level = long_bracket_level(b, i).unwrap();
            match find_long_close(b, i + level + 2, level) {
                Some(end) => {
                    i = end;
                    kind = TokenKind::String;
                }
                None => {
                    errors.push((Span::new(start, b.len()), "unfinished long string".into()));
                    i = b.len();
                    kind = TokenKind::Error;
                }
            }
        } else {
            let rest = &src[i..];
            match SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
                Some(s) => {
                    i += s.len();
                    kind = TokenKind::Op;
                }
                None => {
                    // skip one UTF-8 character
                    i += 1;
                    while i < b.len() && (b[i] & 0xC0) == 0x80 {
                        i += 1;
                    }
                    errors.push((Span::new(start, i), "invalid token".into()));
                    kind = TokenKind::Error;
                }
            }
        }
        tokens.push(Token {
            kind,
            span: Span::new(start, i),
            newline_before: newline,
        });
        newline = false;
    }
    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span::new(b.len(), b.len()),
        newline_before: true,
    });
    LexResult {
        tokens,
        comments,
        errors,
    }
}

/// If `b[i..]` starts a long bracket `[==[`, returns its level.
fn long_bracket_level(b: &[u8], i: usize) -> Option<usize> {
    if b.get(i) != Some(&b'[') {
        return None;
    }
    let mut j = i + 1;
    while b.get(j) == Some(&b'=') {
        j += 1;
    }
    if b.get(j) == Some(&b'[') {
        Some(j - i - 1)
    } else {
        None
    }
}

/// Finds the end (exclusive) of the closing long bracket of `level`.
fn find_long_close(b: &[u8], mut i: usize, level: usize) -> Option<usize> {
    while i < b.len() {
        if b[i] == b']' {
            let mut j = i + 1;
            while b.get(j) == Some(&b'=') {
                j += 1;
            }
            if j - i - 1 == level && b.get(j) == Some(&b']') {
                return Some(j + 1);
            }
            i = j;
        } else {
            i += 1;
        }
    }
    None
}

fn lex_number(b: &[u8], mut i: usize) -> (usize, bool, bool) {
    let mut is_float = false;
    if b[i] == b'0' && matches!(b.get(i + 1), Some(b'x') | Some(b'X')) {
        i += 2;
        let digits_start = i;
        while i < b.len() && (b[i].is_ascii_hexdigit() || b[i] == b'.') {
            if b[i] == b'.' {
                is_float = true;
            }
            i += 1;
        }
        let mut ok = i > digits_start;
        if i < b.len() && (b[i] == b'p' || b[i] == b'P') {
            is_float = true;
            i += 1;
            if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
                i += 1;
            }
            let es = i;
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
            ok &= i > es;
        }
        while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
            ok = false;
            i += 1;
        }
        return (i, is_float, ok);
    }
    while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'.') {
        if b[i] == b'.' {
            if b.get(i + 1) == Some(&b'.') {
                break; // concat operator
            }
            is_float = true;
        }
        i += 1;
    }
    let mut ok = true;
    if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
        is_float = true;
        i += 1;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            i += 1;
        }
        let es = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        ok = i > es;
    }
    while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
        ok = false;
        i += 1;
    }
    (i, is_float, ok)
}

/// Decodes the value of a string literal token (quoted or long bracket).
pub fn unquote(tok: &str) -> String {
    let b = tok.as_bytes();
    if b.first() == Some(&b'[') {
        let level = long_bracket_level(b, 0).unwrap_or(0);
        let open = level + 2;
        let close = level + 2;
        if tok.len() < open + close {
            return String::new();
        }
        let mut inner = &tok[open..tok.len() - close];
        if inner.starts_with("\r\n") {
            inner = &inner[2..];
        } else if inner.starts_with('\n') {
            inner = &inner[1..];
        }
        return inner.to_string();
    }
    if b.len() < 2 {
        return String::new();
    }
    let inner = &b[1..b.len() - 1];
    let mut out: Vec<u8> = Vec::with_capacity(inner.len());
    let mut i = 0;
    while i < inner.len() {
        let c = inner[i];
        if c != b'\\' {
            out.push(c);
            i += 1;
            continue;
        }
        i += 1;
        let Some(&e) = inner.get(i) else { break };
        i += 1;
        match e {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'r' => out.push(b'\r'),
            b'a' => out.push(7),
            b'b' => out.push(8),
            b'f' => out.push(12),
            b'v' => out.push(11),
            b'\\' => out.push(b'\\'),
            b'"' => out.push(b'"'),
            b'\'' => out.push(b'\''),
            b'\n' => out.push(b'\n'),
            b'z' => {
                while i < inner.len() && inner[i].is_ascii_whitespace() {
                    i += 1;
                }
            }
            b'x' => {
                let h = std::str::from_utf8(&inner[i..(i + 2).min(inner.len())]).unwrap_or("");
                if let Ok(v) = u8::from_str_radix(h, 16) {
                    out.push(v);
                }
                i += 2;
            }
            b'u' => {
                if inner.get(i) == Some(&b'{') {
                    let end = inner[i..]
                        .iter()
                        .position(|&c| c == b'}')
                        .map(|p| p + i)
                        .unwrap_or(inner.len());
                    let h = std::str::from_utf8(&inner[i + 1..end]).unwrap_or("");
                    if let Some(ch) = u32::from_str_radix(h, 16).ok().and_then(char::from_u32) {
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                    i = end + 1;
                }
            }
            d if d.is_ascii_digit() => {
                let mut v: u32 = (d - b'0') as u32;
                let mut n = 1;
                while n < 3 && i < inner.len() && inner[i].is_ascii_digit() {
                    v = v * 10 + (inner[i] - b'0') as u32;
                    i += 1;
                    n += 1;
                }
                out.push(v.min(255) as u8);
            }
            other => out.push(other),
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<(TokenKind, String)> {
        let r = lex(src);
        r.tokens
            .iter()
            .map(|t| (t.kind, src[t.span.range()].to_string()))
            .collect()
    }

    #[test]
    fn basic_tokens() {
        let k = kinds("local x: integer = 0x1F .. 1.5e3 --c\n[[s]] a...b");
        let texts: Vec<_> = k.iter().map(|(_, s)| s.as_str()).collect();
        assert_eq!(
            texts,
            vec![
                "local", "x", ":", "integer", "=", "0x1F", "..", "1.5e3", "[[s]]", "a", "...", "b",
                ""
            ]
        );
        assert_eq!(k[5].0, TokenKind::Integer);
        assert_eq!(k[7].0, TokenKind::Float);
        assert_eq!(k[8].0, TokenKind::String);
    }

    #[test]
    fn unquote_escapes() {
        assert_eq!(unquote(r#""a\nb\65\x41\u{48}""#), "a\nbAAH");
        assert_eq!(unquote("[==[\nhello]==]"), "hello");
        assert_eq!(unquote(r"'it\'s'"), "it's");
    }
}
