//! Where the rows of a text start, when its lines are wrapped.
//!
//! A row ends after a newline, or before the character that has no room.  A newline needs
//! none, so a line that just fills a row has no empty one after it.
//!
//! A row that starts in the middle of a line depends on all of the line before it.  So that
//! nothing has to go through a line of many megabytes, each line is divided into
//! stretches of [`STRETCH`] bytes, and the first character that starts in a stretch starts
//! a row too.  Any row is then found from the start of its stretch.  Such a line has a row
//! that is not full at the end of each stretch.

use core::ops::Range;

use edittext::Text;

/// The bytes of a line after which a row starts in any case.
pub const STRETCH: usize = 16 * 1024;

/// The columns from one tab stop to the next.
const TAB: usize = 8;

/// The pixels that `c` takes in a row.
fn width(_c: char) -> usize {
    font::WIDTH
}

/// How lines are wrapped.
pub struct Wrap {
    /// The pixels of a row.
    pub width: usize,
    /// The bytes of a stretch, which are no fewer than those of any character.
    pub stretch: usize,
}

/// Where a row starts, and where its line does.
#[derive(Clone, Copy)]
pub struct Start {
    pub at: usize,
    pub line: usize,
}

/// A row that was laid out.
#[derive(Clone, Copy)]
pub struct Row {
    pub start: Start,
    /// The place after the last character that takes room: that of the newline, the start of
    /// the next row or the end of the text.
    pub end: usize,
    /// How far the characters go.
    pub width: usize,
    /// The next row, if this is not the last of the text.
    pub next: Option<Start>,
}

impl Row {
    /// Whether the place `at` is shown in this row.
    pub fn has(&self, at: usize) -> bool {
        self.start.at <= at && self.next.is_none_or(|next| at < next.at)
    }
}

impl Wrap {
    /// Lay out the row that starts at `start`.  `each` is given the place of every character
    /// in it but the newline, the character, and the pixels of the row that it takes.
    pub fn row(
        &self,
        text: &Text,
        start: Start,
        mut each: impl FnMut(usize, char, Range<usize>),
    ) -> Row {
        let limit = start.line + ((start.at - start.line) / self.stretch + 1) * self.stretch;
        let (mut at, mut x) = (start.at, 0);
        let next = loop {
            if at >= limit {
                break Some(Start { at, ..start });
            }
            let Some((c, len)) = text.char_at(at) else { break None };
            if c == '\n' {
                break Some(Start { at: at + 1, line: at + 1 });
            }
            let after = self.after(c, x);
            if after > self.width && x > 0 {
                break Some(Start { at, ..start });
            }
            each(at, c, x..after);
            (at, x) = (at + len, after);
        };
        Row { start, end: at, width: x, next }
    }

    /// Where `c` ends when it starts at `x`.  A tab goes to the next stop, or to the end of
    /// the row if that comes first.
    fn after(&self, c: char, x: usize) -> usize {
        if c != '\t' {
            return x + width(c);
        }
        let stop = (x + 1).next_multiple_of(TAB * width('0'));
        stop.min(self.width).max(x + width(' '))
    }

    /// The row `count` rows before the one that `at` is in, or the first.
    pub fn back(&self, text: &Text, at: usize, count: usize) -> Start {
        let mut at = text.floor(at);
        let mut left = count;
        loop {
            let first = self.stretch_start(text, at);
            let (mut rows, mut row) = (0, first);
            while let Some(next) = self.next(text, row).filter(|next| next.at <= at) {
                (rows, row) = (rows + 1, next);
            }
            if left == 0 {
                return row;
            }
            if left <= rows {
                return self.forward(text, first, rows - left);
            }
            if first.at == 0 {
                return first;
            }
            left -= rows + 1;
            at = text.previous(first.at);
        }
    }

    /// The row `count` rows after the one at `start`, or the last.
    pub fn forward(&self, text: &Text, start: Start, count: usize) -> Start {
        let mut row = start;
        for _ in 0..count {
            let Some(next) = self.next(text, row) else { break };
            row = next;
        }
        row
    }

    fn next(&self, text: &Text, start: Start) -> Option<Start> {
        self.row(text, start, |_, _, _| ()).next
    }

    /// The first row of the stretch that the character at `at` starts in.
    fn stretch_start(&self, text: &Text, at: usize) -> Start {
        let line = text.line(text.line_at(at)).map_or(0, |line| line.start);
        let start = line + (at - line) / self.stretch * self.stretch;
        let is_inside = text.floor(start) < start;
        Start { at: if is_inside { text.next(start) } else { start }, line }
    }
}
