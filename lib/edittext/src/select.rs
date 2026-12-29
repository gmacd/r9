//! What a click means.

use core::ops::Range;

use crate::{Text, rune};

/// What opens and closes a text that a double click selects.
const PAIRS: [(char, char); 8] = [
    ('{', '}'),
    ('[', ']'),
    ('(', ')'),
    ('<', '>'),
    ('«', '»'),
    ('`', '`'),
    ('\'', '\''),
    ('"', '"'),
];

/// The letters that programming languages and shells put before a quoted text.
const PREFIXES: [char; 6] = ['b', 'r', 'f', 'u', 'L', 'F'];

impl Text {
    /// What a double click at `at` selects, the first of these that there is:
    ///
    /// - Just after one of ``{[(<«`'"`` or just before one of ``}])>»`'"``, the text
    ///   between that and its partner.  Pairs of the same brackets may be between
    ///   them, and quotes in the text don't count.  A quote has its partner on the
    ///   same line, and a `'` between two letters is none, as in `don't`, unless the first
    ///   is a prefix by itself, as in `b'x'`.
    /// - At the start or the end of a line, the line with its newline.
    /// - The word that `at` is in or at an edge of: letters, digits and `_`.
    /// - Nothing: `at..at`.
    pub fn double_click(&self, at: usize) -> Range<usize> {
        let at = self.floor(at);
        let before = self.char_before(at).map(|(c, _)| c);
        let after = self.char_at(at).map(|(c, _)| c);
        let opened = PAIRS
            .iter()
            .find(|pair| before == Some(pair.0) && !self.is_apostrophe(self.previous(at)));
        if let Some(end) = opened.and_then(|&(open, close)| self.partner(at, open, close, true)) {
            return at..end;
        }
        let closed = PAIRS.iter().find(|pair| after == Some(pair.1) && !self.is_apostrophe(at));
        if let Some(start) = closed.and_then(|&(open, close)| self.partner(at, close, open, false))
        {
            return start..at;
        }
        if [before, after].iter().any(|c| c.is_none_or(|c| c == '\n')) {
            return self.line(self.line_at(at)).unwrap_or(at..at);
        }
        self.run(at, is_word)
    }

    /// What a click of button 2 at `at` means: the longest string of letters, digits and
    /// `_.-+/` that `at` is in or at an edge of, or `at..at`.
    pub fn name_at(&self, at: usize) -> Range<usize> {
        self.run(self.floor(at), is_name)
    }

    /// Where the `other` is that belongs to an `own` which ends at `at`, or going back starts
    /// there.
    fn partner(&self, mut at: usize, own: char, other: char, is_forward: bool) -> Option<usize> {
        let mut depth = 0;
        loop {
            let (c, len) = if is_forward { self.char_at(at)? } else { self.char_before(at)? };
            let is_counted =
                c != '\'' || !self.is_apostrophe(if is_forward { at } else { at - len });
            if c == other && is_counted {
                if depth == 0 {
                    return Some(at);
                }
                depth -= 1;
            } else if c == own && is_counted {
                depth += 1;
            } else if c == '\n' && own == other {
                return None;
            }
            at = if is_forward { at + len } else { at - len };
        }
    }

    /// Whether a `'` is at `at` that is between two letters, the first of which is no prefix
    /// of a quoted text.
    fn is_apostrophe(&self, at: usize) -> bool {
        let is_letter = |c: Option<(char, usize)>| c.is_some_and(|(c, _)| c.is_alphabetic());
        let is_prefix = at - self.run_before(at, is_word) == 1
            && self.char_before(at).is_some_and(|(c, _)| PREFIXES.contains(&c));
        self.char_at(at) == Some(('\'', 1))
            && is_letter(self.char_before(at))
            && is_letter(self.char_at(at + 1))
            && !is_prefix
    }

    /// The characters about `at` that are all `wanted`.
    fn run(&self, at: usize, wanted: fn(char) -> bool) -> Range<usize> {
        self.run_before(at, wanted)..self.run_after(at, wanted)
    }

    fn run_before(&self, mut at: usize, wanted: fn(char) -> bool) -> usize {
        while let Some((_, len)) = self.char_before(at).filter(|&(c, _)| wanted(c)) {
            at -= len;
        }
        at
    }

    fn run_after(&self, mut at: usize, wanted: fn(char) -> bool) -> usize {
        while let Some((_, len)) = self.char_at(at).filter(|&(c, _)| wanted(c)) {
            at += len;
        }
        at
    }
}

/// Where the name starts that ends at the end of `bytes`, of the characters that
/// [`Text::name_at`] knows, or their length when there is none.
pub fn name_start(bytes: &[u8]) -> usize {
    let mut start = bytes.len();
    while let Some(last) = start.checked_sub(1) {
        let last = rune::floor(&bytes[..start], last);
        let c = regexp::decode(&bytes[last..start]).and_then(|(rune, _)| char::from_u32(rune));
        if !c.is_some_and(is_name) {
            break;
        }
        start = last;
    }
    start
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn is_name(c: char) -> bool {
    is_word(c) || matches!(c, '.' | '-' | '+' | '/')
}
