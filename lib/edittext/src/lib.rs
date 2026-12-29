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
//! before, until [`Text::end_group`], [`Text::mark`], [`Text::undo`], [`Text::redo`] or
//! [`Text::take_back`] is called.
//!
//! The history has a limit, for the bytes that all changes took out and put in and
//! [`RECORD`] for each change; text put in just after what its group put in last is part of
//! that change.  When a change would go over the limit, the oldest groups are forgotten
//! until a quarter of it is free.  A group that is too large by itself can't be undone, nor
//! can what came before it: [`Changed::is_undoable`] tells.  The memory that the history has
//! may be twice the limit, and while that grows there is the old one besides.
//!
//! A caller that fails halfway through a group calls [`Text::take_back`].  That can't
//! be done for a group that is too large.  [`Text::could_undo`] tells before a change, and to
//! know before the first of a group, add up the
//! bytes that all changes take out and put in, and [`RECORD`] for each: the sum must not be
//! over the limit.
//!
//! # Searching
//!
//! [`regexp`] looks at bytes in one piece.  [`Text::bytes`] gives them without a copy, by
//! moving the gap that the text has where it last changed out of the way.  That takes no
//! memory, and time for at most half of the bytes asked for; the next change moves
//! the gap back.  [`Text::find_address`] finds an [`Address`] such as `/re/`, also from right to
//! left.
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

mod address;
mod batch;
#[cfg(test)]
mod batched;
mod buffer;
mod history;
mod literal;
mod rune;
mod select;
#[cfg(test)]
mod sought;

#[cfg(test)]
#[path = "../../command/src/testalloc.rs"]
mod testalloc;
#[cfg(test)]
mod tests;

pub use address::{Address, AddressError, Patterns, delimited};
pub use batch::{Batch, BatchError};
pub use history::{Mark, RECORD};
pub use select::name_start;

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
        let after = self.at.saturating_add(self.old);
        let moved = |place: usize| (place - self.old).saturating_add(self.new);
        let end = match range.end {
            end if end <= self.at => end,
            end if end >= after => moved(end),
            _ => self.at,
        };
        let start = match range.start {
            _ if range.is_empty() => end,
            start if start < self.at => start,
            start => moved(start.max(after)),
        };
        start.min(end)..end
    }

    /// The bytes that were taken out and put in.
    fn len(&self) -> usize {
        self.old + self.new
    }
}

/// What [`Text::change`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Changed {
    pub change: Change,
    /// Whether its group can be undone.  When not, the group is too large for the history,
    /// which now has nothing to undo.
    pub is_undoable: bool,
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
    pub fn change(&mut self, range: Range<usize>, new: &[u8]) -> Result<Changed, NoMemory> {
        let range = self.whole(range);
        let change = Change { at: range.start, old: range.len(), new: new.len() };
        if change.len() > 0 {
            self.history.reserve(change)?;
            self.buffer.reserve(change.new.saturating_sub(change.old))?;
            let old = self.buffer.slices(range).into_iter();
            self.history.add(change, old.chain([new]));
            self.buffer.splice(change.at, change.old, new);
        }
        Ok(Changed { change, is_undoable: !self.history.is_lost() })
    }

    /// Whether a change that puts `new` bytes in place of the text in `range` could be undone
    /// if it were the next, or its group is too large for the history then.
    pub fn could_undo(&self, range: Range<usize>, new: usize) -> bool {
        let range = self.whole(range);
        self.history.can_keep(Change { at: range.start, old: range.len(), new })
    }

    /// Make all changes of a [`Batch`], which belong to one group.  `each` is given them in order,
    /// each with the place where it is then.  Return whether the group can be undone.
    ///
    /// It takes time for the changes and for the bytes from the first of them to the last.  What is
    /// between two that are very near counts as changed for the history, and in the changes that
    /// undo and redo give.
    pub fn change_all(
        &mut self,
        batch: &Batch,
        mut each: impl FnMut(Change),
    ) -> Result<bool, NoMemory> {
        let (bytes, records) = batch.cost();
        if records == 0 {
            return Ok(true);
        }
        self.history.reserve_all(bytes, records)?;
        self.buffer.reserve(batch.growth())?;
        self.history.make_room(bytes, records);
        let (mut put, mut taken) = (0, 0);
        for run in batch.runs() {
            let at = run.old.start + put - taken;
            let old = self.buffer.slices(at..at + run.old.len());
            let change = Change { at, old: run.old.len(), new: run.new_len() };
            self.history.add(change, old.into_iter().chain(run.pieces(old)));
            for (change, new) in run.changes() {
                let change = Change { at: change.at + put - taken, ..change };
                self.buffer.splice_first(change.at, change.old, new);
                (put, taken) = (put + change.new, taken + change.old);
                each(change);
            }
        }
        self.buffer.settle();
        Ok(!self.history.is_lost())
    }

    /// Whether all changes of `batch` could be undone if they were the next.
    pub fn could_undo_all(&self, batch: &Batch) -> bool {
        let (bytes, records) = batch.cost();
        self.history.can_keep_all(bytes, records)
    }

    /// The most that the history may have.
    pub fn history_limit(&self) -> usize {
        self.history.limit()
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

    /// Undo the group that is not ended yet, as [`undo`](Text::undo) does, and forget it, so
    /// that it can't be redone.  It is `None`, and the text stays as it is, when no such group has
    /// changed anything, or the group is too large for the history.
    ///
    /// Whoever may need this calls [`end_group`](Text::end_group) before the first change, and
    /// not [`mark`](Text::mark) before the last, which starts a new group.
    /// What could be redone before that change is lost all the same.
    pub fn take_back(&mut self, each: impl FnMut(Change)) -> Option<Range<usize>> {
        let is_open = self.history.is_open();
        self.end_group();
        if !is_open {
            return None;
        }
        let changed = self.undo(each);
        self.history.drop_undone();
        changed
    }

    fn replay(&mut self, is_redo: bool, mut each: impl FnMut(Change)) -> Option<Range<usize>> {
        self.end_group();
        let count = self.history.group(is_redo)?;
        let mut changed: Option<Range<usize>> = None;
        for _ in 0..count {
            let (change, new) = self.history.step(is_redo);
            self.buffer.splice_first(change.at, change.old, new);
            let Range { start, end } = change.range();
            changed = Some(changed.map_or(start..end, |changed| {
                let changed = change.adjust(changed);
                changed.start.min(start)..changed.end.max(end)
            }));
            each(change);
        }
        self.buffer.settle();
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

    /// Mark the text as it is, when its bytes are taken to be saved.  The next change starts a
    /// new group, so that undo can come back to this text.
    pub fn mark(&mut self) -> Mark {
        self.end_group();
        self.history.now()
    }

    /// Take the text as it was at `mark` for what is saved, or with `None` nothing, as when
    /// saving broke off halfway.  The mark must be one of this text's own: another's may
    /// stand for something else here.
    pub fn mark_saved(&mut self, mark: Option<Mark>) {
        self.history.mark_saved(mark);
    }

    /// Whether the text is not the one that was saved, also after undo and redo.  Changes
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
        let (rune, len) = regexp::decode(&side[at - base..])?;
        Some((char::from_u32(rune).unwrap_or(char::REPLACEMENT_CHARACTER), len))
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
        literal::find(self.bytes(0..self.len()), wanted, from)
    }

    /// Where the text in `range` is again after its end, or else the first in the text.  That
    /// may be `range` itself.
    pub fn find_again(&mut self, range: Range<usize>) -> Option<Range<usize>> {
        let range = self.whole(range);
        let text = self.bytes(0..self.len());
        literal::find(text, &text[range.clone()], range.end)
    }

    /// `range` with ends that are places.
    fn whole(&self, range: Range<usize>) -> Range<usize> {
        let start = self.floor(range.start);
        start..self.floor(range.end).max(start)
    }
}
