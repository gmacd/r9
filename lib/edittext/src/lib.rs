//! The text of a window's body or tag, in an editor like Plan 9's `acme`.
//!
//! # Places
//!
//! A text is bytes that should be UTF-8.  Others are kept as they are: a byte that is no
//! part of a rune is a character by itself, as in [`regexp`].  A place is an offset in
//! bytes, from 0 to the length.  Every function takes a place inside a character for the
//! start of that character, and one past the end for the end, so no change and no move
//! splits a character.  The end of a range that is before its start counts as its start.
//!
//! Bad bytes can become a character when a change brings them together, as an 0xc3 put
//! before an 0xa9 does.  The place between them is inside a character then.
//!
//! # Lines
//!
//! They are counted from 1, and each but the last ends with its newline.  So a text has
//! one line more than newlines, the last is empty when the text ends with a newline, and
//! the empty text has one line.  Characters are counted from 0, as in `#n`.
//!
//! # Undo
//!
//! Changes are undone and redone by groups.  A change belongs to the group of the one
//! before, until [`Text::end_group`] is called or something is undone, redone or saved.
//!
//! The history has a limit, for the bytes that all changes took out and put in and
//! [`RECORD`] for each change; text put in just after what its group put in last is part of
//! that change.  When a change would go over the limit, the oldest groups are forgotten
//! until a quarter of it is free.  A group that is too large by itself can't be undone, nor
//! can what came before it.  The memory that the history has may be twice the limit, and
//! while that grows there is the old one besides.
//!
//! # Searching
//!
//! [`regexp`] looks at bytes in one piece.  [`Text::bytes`] gives them without a copy, by
//! moving the gap that the text has where it last changed out of the way.  That takes no
//! memory, and time for at most half of the bytes asked for; the next change moves
//! the gap back.  An expression can't be searched for backwards, since [`regexp`] goes only
//! forwards: whoever needs it goes through the matches before a place, which costs a search
//! of all the text before it.
//!
//! # Memory
//!
//! What fails for want of memory leaves the text and its history as they were.  A text
//! has an eighth of its length to grow, and when that is used up it is copied to larger
//! memory.  It does not give memory back, so undo and redo, which only go to lengths it has
//! had, always work.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod buffer;
mod history;
mod rune;
mod select;

#[cfg(test)]
#[path = "../../command/src/testalloc.rs"]
mod testalloc;
#[cfg(test)]
mod tests;

pub use history::RECORD;
pub use select::Place;

use alloc::collections::TryReserveError;
use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use regexp::{Match, Regexp};

use buffer::{Buffer, Unit};
use history::History;

/// There is no memory for what was asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoMemory;

impl fmt::Display for NoMemory {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad("out of memory")
    }
}

impl From<TryReserveError> for NoMemory {
    fn from(_: TryReserveError) -> NoMemory {
        NoMemory
    }
}

/// A change that was made: at `at`, `new` bytes are in place of `old`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
    pub at: usize,
    pub old: usize,
    pub new: usize,
}

impl Change {
    /// The bytes that were put in.
    pub fn range(&self) -> Range<usize> {
        self.at..self.at + self.new
    }

    /// Where the text is after the change that was in `range` before it.  What was put in
    /// is not part of it, unless it is in the middle.  An empty range stays before what is
    /// put in there.
    pub fn adjust(&self, range: Range<usize>) -> Range<usize> {
        let after = self.at + self.old;
        let end = match range.end {
            end if end <= self.at => end,
            end if end >= after => end - self.old + self.new,
            _ => self.at,
        };
        let start = match range.start {
            _ if range.is_empty() => end,
            start if start < self.at => start,
            start => start.max(after) - self.old + self.new,
        };
        start.min(end)..end
    }

    /// The bytes that were taken out and put in.
    fn len(&self) -> usize {
        self.old + self.new
    }
}

/// A text that can be changed, and its history.
pub struct Text {
    buffer: Buffer,
    history: History,
}

impl Text {
    /// A text of `bytes`, which counts as saved, whose history is limited to
    /// `history_limit` bytes.
    pub fn new(bytes: Vec<u8>, history_limit: usize) -> Result<Text, NoMemory> {
        Ok(Text { buffer: Buffer::new(bytes)?, history: History::new(history_limit) })
    }

    /// The number of bytes.
    pub fn len(&self) -> usize {
        self.buffer.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Put `new` in place of the text in `range`.
    pub fn change(&mut self, range: Range<usize>, new: &[u8]) -> Result<Change, NoMemory> {
        let range = self.whole(range);
        let change = Change { at: range.start, old: range.len(), new: new.len() };
        if change.len() > 0 {
            self.history.reserve(change.len())?;
            self.buffer.reserve(change.new.saturating_sub(change.old))?;
            self.history.add(change, self.buffer.slices(range), new);
            self.buffer.splice(change.at, change.old, new);
        }
        Ok(change)
    }

    /// Have the next change start a new group.
    pub fn end_group(&mut self) {
        self.history.end_group();
    }

    /// Undo the last group, and return where the text changed, from the first place to
    /// the last, or `None` when there is nothing to undo.  `each` is given the changes that
    /// this makes, in order.  It needs no memory.
    pub fn undo(&mut self, each: impl FnMut(Change)) -> Option<Range<usize>> {
        self.replay(false, each)
    }

    /// Do again the group that was undone last, as [`undo`](Text::undo) does.  There is none
    /// after a change.
    pub fn redo(&mut self, each: impl FnMut(Change)) -> Option<Range<usize>> {
        self.replay(true, each)
    }

    fn replay(&mut self, is_redo: bool, mut each: impl FnMut(Change)) -> Option<Range<usize>> {
        let count = self.history.group(is_redo)?;
        let mut changed: Option<Range<usize>> = None;
        for _ in 0..count {
            let (change, new) = self.history.step(is_redo);
            self.buffer.splice(change.at, change.old, new);
            let Range { start, end } = change.range();
            changed = Some(changed.map_or(start..end, |changed| {
                let changed = change.adjust(changed);
                changed.start.min(start)..changed.end.max(end)
            }));
            each(change);
        }
        changed.map(|Range { start, end }| {
            let last = self.floor(end);
            self.floor(start)..if last == end { end } else { self.next(last) }
        })
    }

    /// Whether there is something to undo.
    pub fn can_undo(&self) -> bool {
        self.history.group(false).is_some()
    }

    /// Whether there is something to redo.
    pub fn can_redo(&self) -> bool {
        self.history.group(true).is_some()
    }

    /// Take the text as it is for saved.  The next change starts a new group.
    pub fn mark_saved(&mut self) {
        self.history.mark_saved();
    }

    /// Whether the text was changed since it was saved and that is not undone.  Changes
    /// count, not what they come to: a character put in and deleted is two.
    pub fn is_changed(&self) -> bool {
        !self.history.is_saved()
    }

    /// The number of lines.
    pub fn lines(&self) -> usize {
        self.line_at(self.len())
    }

    /// The line `n` with its newline.
    pub fn line(&self, n: usize) -> Option<Range<usize>> {
        let newline = |n| self.buffer.find(Unit::Newline, n).map(|at| at + 1);
        let before = n.checked_sub(1)?;
        let start = before.checked_sub(1).map_or(Some(0), newline)?;
        Some(start..newline(before).unwrap_or(self.len()))
    }

    /// The number of the line that `at` is in.
    pub fn line_at(&self, at: usize) -> usize {
        self.buffer.count_before(self.floor(at)).newlines + 1
    }

    /// The place that has `n` characters before it.
    pub fn after_chars(&self, n: usize) -> Option<usize> {
        let place = self.buffer.find(Unit::Char, n);
        place.or_else(|| (n == self.chars_before(self.len())).then(|| self.len()))
    }

    /// The number of characters before `at`.
    pub fn chars_before(&self, at: usize) -> usize {
        self.buffer.count_before(self.floor(at)).chars
    }

    /// The character at `at` and its length.  A bad byte is
    /// [`char::REPLACEMENT_CHARACTER`] with the length 1, and that character itself has 3.
    pub fn char_at(&self, at: usize) -> Option<(char, usize)> {
        let at = self.floor(at);
        let (side, base) = self.buffer.side(at);
        rune::decode(&side[at - base..])
    }

    /// The character before `at` and its length.
    pub fn char_before(&self, at: usize) -> Option<(char, usize)> {
        self.char_at(self.floor(at).checked_sub(1)?)
    }

    /// The place `at`, or the start of the character that it is inside.
    pub fn floor(&self, at: usize) -> usize {
        let at = at.min(self.len());
        let (side, base) = self.buffer.side(at);
        base + rune::floor(side, at - base)
    }

    /// The place one character after `at`, or the end.
    pub fn next(&self, at: usize) -> usize {
        let at = self.floor(at);
        at + self.char_at(at).map_or(0, |(_, len)| len)
    }

    /// The place one character before `at`, or 0.
    pub fn previous(&self, at: usize) -> usize {
        self.floor(self.floor(at).saturating_sub(1))
    }

    /// The text in `range`, in two pieces that come one after the other.  Each has whole
    /// characters, and any may be empty.
    pub fn slices(&self, range: Range<usize>) -> [&[u8]; 2] {
        self.buffer.slices(self.whole(range))
    }

    /// The text in `range` in one piece.
    pub fn bytes(&mut self, range: Range<usize>) -> &[u8] {
        let range = self.whole(range);
        self.buffer.joined(range)
    }

    /// The first match that starts at `from` or after it, or else the first in the text,
    /// which may go on past `from`.
    pub fn find(&mut self, regexp: &Regexp, from: usize) -> Option<Match> {
        let from = self.floor(from);
        let text = self.bytes(0..self.len());
        regexp.find_at(text, from).or_else(|| regexp.find(text))
    }

    /// Where `wanted` is, letter for letter: the first place at `from` or after it, or else
    /// the first in the text.  The empty string is nowhere.
    pub fn find_literal(&mut self, wanted: &[u8], from: usize) -> Option<Range<usize>> {
        let from = self.floor(from);
        let text = self.bytes(0..self.len());
        let first = wanted.first()?;
        let is_place = |at| rune::floor(text, at) == at;
        let find = |from: usize| {
            let windows = text[from..].windows(wanted.len()).enumerate();
            let mut found = windows
                .filter(|(_, window)| window[0] == *first && *window == wanted)
                .map(|(at, _)| from + at..from + at + wanted.len());
            found.find(|found| is_place(found.start) && is_place(found.end))
        };
        find(from).or_else(|| find(0))
    }

    /// `range` with ends that are places.
    fn whole(&self, range: Range<usize>) -> Range<usize> {
        let start = self.floor(range.start);
        start..self.floor(range.end).max(start)
    }
}
