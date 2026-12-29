//! What a click means.

use core::ops::Range;

use crate::Text;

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

/// The name of a file and an address in it, as [`Text::place_at`] finds them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    /// The name, which is empty when there is none.
    pub name: Range<usize>,
    /// The address, without the colon before it.
    pub address: Option<Range<usize>>,
}

impl Text {
    /// What a double click at `at` selects, the first of these that there is:
    ///
    /// - Just after one of ``{[(<«`'"`` or just before one of ``}])>»`'"``, the text
    ///   between that and its partner.  Pairs of the same brackets may be between
    ///   them, and quotes in the text don't count.  A quote has its partner on the
    ///   same line.
    /// - At the start or the end of a line, the line with its newline.
    /// - The word that `at` is in or at an edge of: letters, digits and `_`.
    /// - Nothing: `at..at`.
    pub fn double_click(&self, at: usize) -> Range<usize> {
        let at = self.floor(at);
        let before = self.char_before(at).map(|(c, _)| c);
        let after = self.peek(at);
        let opened = PAIRS.iter().find(|pair| before == Some(pair.0));
        if let Some(end) = opened.and_then(|&(open, close)| self.partner(at, open, close, true)) {
            return at..end;
        }
        let closed = PAIRS.iter().find(|pair| after == Some(pair.1));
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

    /// What a click of button 3 at `at` means: a name as [`name_at`](Text::name_at) finds it,
    /// and the address that follows it after a colon.  The click may be in either.
    ///
    /// An address is one or more of `n`, `#n`, `/re/`, `?re?`, `$` and `.`, with one of
    /// `+-,;` between two, and maybe a sign before each.  An expression ends on its line;
    /// without a delimiter at its end it ends at a blank.  An address isn't one when a
    /// letter, a digit, `_` or `/` follows, so that `a:/usr/bin` has none.
    ///
    /// In `file:27:5` the address is `27`, also for a click on the `5`.  In `:27` the
    /// name is empty.
    pub fn place_at(&self, at: usize) -> Place {
        let at = self.floor(at);
        let mut colon = self.line(self.line_at(at)).map_or(at, |line| line.start);
        while colon < at {
            let mut next = self.next(colon);
            if self.peek(colon) == Some(':')
                && let Some(end) = self.address(next)
            {
                let column = self.digits(end + 1).filter(|_| self.peek(end) == Some(':'));
                if at <= column.unwrap_or(end) {
                    let name = self.run_before(colon, is_name)..colon;
                    return Place { name, address: Some(next..end) };
                }
                next = column.unwrap_or(end);
            }
            colon = next;
        }
        let name = self.run(at, is_name);
        let start = name.end + 1;
        let end = self.address(start).filter(|_| self.peek(name.end) == Some(':'));
        Place { name, address: end.map(|end| start..end) }
    }

    fn peek(&self, at: usize) -> Option<char> {
        self.char_at(at).map(|(c, _)| c)
    }

    /// Where the `other` is that belongs to an `own` which ends at `at`, or going back starts
    /// there.
    fn partner(&self, mut at: usize, own: char, other: char, is_forward: bool) -> Option<usize> {
        let mut depth = 0;
        loop {
            let (c, len) = if is_forward { self.char_at(at)? } else { self.char_before(at)? };
            if c == other {
                if depth == 0 {
                    return Some(at);
                }
                depth -= 1;
            } else if c == own {
                depth += 1;
            } else if c == '\n' && own == other {
                return None;
            }
            at = if is_forward { at + len } else { at - len };
        }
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

    /// Where the address ends that starts at `at`.
    fn address(&self, at: usize) -> Option<usize> {
        let mut end = self.term(at)?;
        while let Some('+' | '-' | ',' | ';') = self.peek(end)
            && let Some(after) = self.term(end + 1)
        {
            end = after;
        }
        self.peek(end).is_none_or(|c| !is_word(c) && c != '/').then_some(end)
    }

    /// Where one part of an address ends, which has no `+-,;` but a sign before it.
    fn term(&self, at: usize) -> Option<usize> {
        let at = if let Some('+' | '-') = self.peek(at) { at + 1 } else { at };
        match self.peek(at)? {
            '0'..='9' => self.digits(at),
            '#' => self.digits(at + 1),
            '$' | '.' => Some(at + 1),
            delimiter @ ('/' | '?') => self.expression(at + 1, delimiter),
            _ => None,
        }
    }

    fn digits(&self, at: usize) -> Option<usize> {
        let end = self.run_after(at, |c| c.is_ascii_digit());
        (end > at).then_some(end)
    }

    /// Where the expression ends that starts at `start`, with its delimiter if it has one.
    fn expression(&self, start: usize, delimiter: char) -> Option<usize> {
        let mut at = start;
        let mut blank = None;
        while let Some((c, len)) = self.char_at(at).filter(|&(c, _)| c != '\n') {
            if c == delimiter {
                return (at > start).then_some(at + 1);
            }
            if c == ' ' || c == '\t' {
                blank = blank.or(Some(at));
            }
            at += len;
            if c == '\\' && self.peek(at) != Some('\n') {
                at = self.next(at);
            }
        }
        Some(blank.unwrap_or(at)).filter(|&end| end > start)
    }
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn is_name(c: char) -> bool {
    is_word(c) || matches!(c, '.' | '-' | '+' | '/')
}
