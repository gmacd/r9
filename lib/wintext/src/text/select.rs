//! The part of the text that is selected, and what a place in the view is in the text.
//!
//! A selection is two places in the text, each before a character or at the end.  It stays on its
//! characters when the text grows, scrolls, loses its first rows or is wrapped anew.

use alloc::vec::Vec;
use core::ops::Range;

use super::{Cells, Text};

/// The pairs that a double click just inside of selects what is between, over lines too.
const BRACKETS: [(u8, u8); 5] =
    [(b'(', b')'), (b'[', b']'), (b'{', b'}'), (b'<', b'>'), (0xab, 0xbb)];

/// Those that begin and end alike, on one line.
const QUOTES: &[u8] = b"\"'`";

impl Text {
    /// The places between which characters are selected, which are the same when none are.
    pub fn selected(&self) -> Range<usize> {
        let (from, to) = self.selection;
        from.min(to)..from.max(to)
    }

    /// The place at the end of the text.
    pub fn last_place(&self) -> usize {
        self.chars.len()
    }

    /// Select from the place `from` to the place `to`, and draw what differs.
    pub fn select(&mut self, from: usize, to: usize) {
        let before = self.selected();
        self.selection = (from, to);
        let after = self.selected();
        let joined = before.start.min(after.start)..before.end.max(after.end);
        let differing = match (before.is_empty(), after.is_empty()) {
            (true, true) => return,
            (true, false) => [after, 0..0],
            (false, true) => [before, 0..0],
            _ => {
                [joined.start..before.start.max(after.start), before.end.min(after.end)..joined.end]
            }
        };
        differing.into_iter().filter(|part| !part.is_empty()).for_each(|part| self.mark_part(part));
    }

    /// Select from where the last selection was begun to the place `to`.
    pub fn select_to(&mut self, to: usize) {
        self.select(self.selection.0, to);
    }

    /// Say that the rows with the characters `part` changed.
    fn mark_part(&mut self, part: Range<usize>) {
        let first = self.row_of(part.start).max(self.top);
        let last = self.row_of(part.end - 1).min(self.top + self.height - 1);
        if first <= last {
            let rows = first - self.top..last - self.top + 1;
            self.mark_cells(Cells { columns: 0..self.columns, rows });
        }
    }

    /// The row that the character at `place` is in.
    fn row_of(&self, place: usize) -> usize {
        let is_at = |start: &u32| start.wrapping_sub(self.base) as usize <= place;
        self.rows.partition_point(is_at) - 1
    }

    /// The place in `row` of the view that is nearest to `x`, in pixels from the left.
    pub fn place_at(&self, x: usize, row: usize) -> usize {
        let row = self.top + row;
        if row >= self.rows.len() {
            return self.chars.len();
        }
        let chars = self.row(row);
        let mut start = 0;
        for (place, &c) in chars.clone().zip(self.chars.range(chars.clone())) {
            let end = self.after(start, c);
            if c == b'\n' || 2 * x < (start + end) * font::WIDTH {
                return place;
            }
            start = end;
        }
        chars.end
    }

    /// What two clicks at `place` select: what is in brackets or quotes, just inside of one of
    /// them, or the line, without its newline, at one of its ends, or the word.
    pub fn select_around(&mut self, place: usize) {
        let found = self.bracketed(place).or_else(|| self.quoted(place));
        let Range { start, end } = found.unwrap_or_else(|| {
            let line = self.line(place);
            if place == line.start || place == line.end { line } else { self.word(place) }
        });
        self.select(start, end);
    }

    fn before(&self, place: usize) -> Option<u8> {
        self.chars.get(place.checked_sub(1)?).copied()
    }

    /// How many characters from `place` on, or before it, are such that `is_one`.
    fn run(&self, place: usize, is_one: impl Fn(u8) -> bool) -> Range<usize> {
        let before = self.chars.range(..place).rev().take_while(|&&c| is_one(c)).count();
        let after = self.chars.range(place..).take_while(|&&c| is_one(c)).count();
        place - before..place + after
    }

    fn line(&self, place: usize) -> Range<usize> {
        self.run(place, |c| c != b'\n')
    }

    fn word(&self, place: usize) -> Range<usize> {
        self.run(place, |c| c == b'_' || char::from(c).is_alphanumeric())
    }

    /// What is between the bracket that `place` is just inside of and the one that belongs to it.
    fn bracketed(&self, place: usize) -> Option<Range<usize>> {
        let starts = |c| BRACKETS.into_iter().find(|&(open, _)| c == Some(open));
        let ends = |c| BRACKETS.into_iter().find(|&(_, close)| c == Some(close));
        if let Some((open, close)) = starts(self.before(place)) {
            let len = matching(self.chars.range(place..), close, open)?;
            return Some(place..place + len);
        }
        let (open, close) = ends(self.chars.get(place).copied())?;
        let len = matching(self.chars.range(..place).rev(), open, close)?;
        Some(place - len..place)
    }

    /// The same for quotes, in one line.
    fn quoted(&self, place: usize) -> Option<Range<usize>> {
        let quote = |c: Option<u8>| c.filter(|c| QUOTES.contains(c));
        let line = self.line(place);
        if let Some(quote) = quote(self.before(place))
            && let Some(len) = self.chars.range(place..line.end).position(|&c| c == quote)
        {
            return Some(place..place + len);
        }
        let quote = quote(self.chars.get(place).copied())?;
        let len = self.chars.range(line.start..place).rev().position(|&c| c == quote)?;
        Some(place - len..place)
    }

    /// The characters of `part`, as UTF-8.
    pub fn copy(&self, part: Range<usize>) -> Vec<u8> {
        let mut copy = Vec::with_capacity(self.copy_len(part.clone()));
        for &c in self.chars.range(part) {
            copy.extend_from_slice(char::from(c).encode_utf8(&mut [0; 2]).as_bytes());
        }
        copy
    }

    /// The bytes that [`copy`](Text::copy) gives.
    pub fn copy_len(&self, part: Range<usize>) -> usize {
        self.chars.range(part).map(|c| 1 + usize::from(!c.is_ascii())).sum()
    }

    /// The first row of the view, the rows that it has room for, and all rows that there are.
    pub fn view(&self) -> (usize, usize, usize) {
        (self.top, self.height, self.rows.len())
    }

    /// Whether [`scroll`](Text::scroll) by `rows` would move the view.
    pub fn can_scroll(&self, rows: isize) -> bool {
        self.top.saturating_add_signed(rows).min(self.end()) != self.top
    }

    /// Have the view stay where it is, though more text comes, or follow the end if it did not.
    pub fn toggle_following(&mut self) {
        self.is_following = !self.is_following;
        self.settle();
    }
}

/// How many of `chars` are before the bracket `close` that belongs to an `open` before them all.
fn matching<'a>(chars: impl Iterator<Item = &'a u8>, close: u8, open: u8) -> Option<usize> {
    let mut depth = 0;
    for (at, &c) in chars.enumerate() {
        if c == close && depth == 0 {
            return Some(at);
        }
        depth = depth + usize::from(c == open) - usize::from(c == close);
    }
    None
}
