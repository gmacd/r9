//! The words of requests, and what escapes stand for.

use alloc::string::String;
use alloc::vec::Vec;

/// A blank that no line ends at.
pub const FIXED_BLANK: char = '\u{a0}';

/// What a line ends with that the next is joined to.
pub const JOINED: char = '\u{2060}';

/// `text` with its escapes replaced, and without a comment.
pub fn plain(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('"') | None => break,
            Some('e') => out.push('\\'),
            Some(' ' | '0') => out.push(FIXED_BLANK),
            Some('&' | '|' | '^' | '%') => {}
            Some('c') => out.push(JOINED),
            Some('f') => {
                chars.next();
            }
            Some('(') => match (chars.next(), chars.next()) {
                (Some('e'), Some('m')) => out.push('—'),
                (first, second) => out.extend(first.into_iter().chain(second)),
            },
            Some('*') => {
                if chars.next() == Some('R') {
                    out += "(Reg.)";
                }
            }
            Some(other) => out.push(other),
        }
    }
    out
}

/// The words of a request, with their escapes replaced.  One in quotes can have blanks, and a quote
/// that is written twice.
pub fn arguments(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut rest = without_comment(text).trim_start_matches([' ', '\t']);
    while !rest.is_empty() {
        let mut word = String::new();
        if let Some(quoted) = rest.strip_prefix('"') {
            rest = quoted;
            loop {
                let (part, after) = rest.split_once('"').unwrap_or((rest, ""));
                word += part;
                rest = after;
                let Some(after) = rest.strip_prefix('"') else { break };
                word.push('"');
                rest = after;
            }
        } else {
            let len = word_len(rest);
            word += &rest[..len];
            rest = &rest[len..];
        }
        words.push(plain(&word));
        rest = rest.trim_start_matches([' ', '\t']);
    }
    words
}

/// The length of the word at the start of `text`.  A blank after a backslash doesn't end it.
fn word_len(text: &str) -> usize {
    let mut is_escaped = false;
    for (at, c) in text.char_indices() {
        if !is_escaped && matches!(c, ' ' | '\t') {
            return at;
        }
        is_escaped = c == '\\' && !is_escaped;
    }
    text.len()
}

fn without_comment(text: &str) -> &str {
    text.split_once("\\\"").map_or(text, |(text, _)| text)
}
