//! The words, numbers and signs of a template.

use std::ops::Range;

use super::{InlineError, InlineErrorKind};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(super) enum Token<'a> {
    /// A mnemonic, a register, a label.
    Word(&'a str),
    Number(u64),
    /// What stands between quotes.
    Text(&'a str),
    /// `$`, the offset of the statement.
    Here,
    /// `$$`, the start of the code.
    Start,
    Sign(char),
}

pub(super) type Spanned<'a> = (Token<'a>, Range<usize>);

/// The statements of `src`, which end at a line's end or a `;`. One that cannot be read is
/// an error and left out.
pub(super) fn statements<'a>(src: &'a str, errors: &mut Vec<InlineError>) -> Vec<Vec<Spanned<'a>>> {
    let mut all = Vec::new();
    let mut current = Vec::new();
    let mut bad = false;
    let mut at = 0;
    while let Some(c) = src[at..].chars().next() {
        let rest = &src[at..];
        let span = |more: fn(char) -> bool| rest.find(|c| !more(c)).unwrap_or(rest.len());
        let mut fail = |len: usize, why| {
            errors.push(InlineError {
                range: at..at + len,
                kind: InlineErrorKind::Syntax(why),
            });
            bad = true;
            (None, len)
        };
        let (token, len) = match c {
            '\n' | ';' => {
                let statement = std::mem::take(&mut current);
                if !std::mem::take(&mut bad) && !statement.is_empty() {
                    all.push(statement);
                }
                (None, 1)
            }
            _ if c.is_whitespace() => (None, c.len_utf8()),
            'a'..='z' | 'A'..='Z' | '_' | '.' => {
                let len = span(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
                (Some(Token::Word(&rest[..len])), len)
            }
            '0'..='9' => {
                let len = span(|c| c.is_ascii_alphanumeric() || c == '_');
                match number(&rest[..len]) {
                    Some(value) => (Some(Token::Number(value)), len),
                    None => fail(
                        len,
                        "a number is decimal, or hexadecimal as in `0x1F` or `1Fh`, and has at most 64 bits",
                    ),
                }
            }
            '\'' | '"' => {
                let line = rest.lines().next().unwrap_or(rest);
                match line[1..].find(c) {
                    Some(len) => (Some(Token::Text(&line[1..=len])), len + 2),
                    None => fail(line.len(), "the text has no closing quote on its line"),
                }
            }
            '$' if rest.starts_with("$$") => (Some(Token::Start), 2),
            '$' => (Some(Token::Here), 1),
            ',' | ':' | '[' | ']' | '(' | ')' | '+' | '-' | '*' => (Some(Token::Sign(c)), 1),
            _ => fail(c.len_utf8(), "this character has no meaning here"),
        };
        if let Some(token) = token {
            current.push((token, at..at + len));
        }
        at += len;
    }
    if !bad && !current.is_empty() {
        all.push(current);
    }
    all
}

/// `31`, `0x1F` or `1Fh`. A leading zero is octal to some assemblers and nothing to others,
/// so a decimal number has none.
fn number(text: &str) -> Option<u64> {
    if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        return u64::from_str_radix(hex, 16).ok();
    }
    if let Some(hex) = text.strip_suffix(['h', 'H']) {
        return u64::from_str_radix(hex, 16).ok();
    }
    if text.len() > 1 && text.starts_with('0') {
        return None;
    }
    text.parse().ok()
}
