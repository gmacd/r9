//! Changes that are made all at once.

use alloc::vec::Vec;
use core::ops::Range;

use crate::{Change, NoMemory, RECORD};

/// Two changes with fewer bytes between them are one for the history: a record of its own for the
/// second would take more than those bytes twice.
const NEAR: usize = RECORD / 2;

/// Changes to a text whose places are all in the text as it was before the first.  Each is
/// after the one before.  What is put in at one place is there in the order it was added.
#[derive(Default)]
pub struct Batch {
    changes: Vec<Change>,
    /// What they put in, one after another.
    bytes: Vec<u8>,
}

/// Why a change was not added.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchError {
    /// It begins before the end of the last.
    NotInOrder,
    NoMemory,
}

impl From<NoMemory> for BatchError {
    fn from(_: NoMemory) -> BatchError {
        BatchError::NoMemory
    }
}

impl Batch {
    /// Add a change that puts `pieces` in place of the text in `range`, whose ends are places.
    pub fn add(&mut self, range: Range<usize>, pieces: [&[u8]; 2]) -> Result<(), BatchError> {
        self.add_with(range, |bytes| {
            bytes.try_reserve(pieces[0].len() + pieces[1].len()).map_err(NoMemory::from)?;
            pieces.into_iter().for_each(|piece| bytes.extend_from_slice(piece));
            Ok(())
        })
    }

    /// Add a change that puts what `write` adds to the bytes it is given in place of the text in
    /// `range`, whose ends are places.  When that fails nothing is added.  A change of nothing to
    /// nothing isn't kept.
    pub fn add_with<E: From<BatchError>>(
        &mut self,
        range: Range<usize>,
        write: impl FnOnce(&mut Vec<u8>) -> Result<(), E>,
    ) -> Result<(), E> {
        if self.changes.last().is_some_and(|last| range.start < last.at + last.old) {
            return Err(BatchError::NotInOrder.into());
        }
        self.changes.try_reserve(1).map_err(|_| BatchError::NoMemory)?;
        let before = self.bytes.len();
        if let Err(error) = write(&mut self.bytes) {
            self.bytes.truncate(before);
            return Err(error);
        }
        let change = Change { at: range.start, old: range.len(), new: self.bytes.len() - before };
        if change.len() > 0 {
            self.changes.push(change);
        }
        Ok(())
    }

    /// The number of changes.
    pub fn len(&self) -> usize {
        self.changes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.changes.is_empty()
    }

    /// How many bytes all changes put in.
    pub fn new_len(&self) -> usize {
        self.bytes.len()
    }

    /// Forget all changes, but not the memory.
    pub fn clear(&mut self) {
        self.changes.clear();
        self.bytes.clear();
    }

    /// The changes in runs of those that are near each other.
    pub(crate) fn runs(&self) -> impl Iterator<Item = Run<'_>> {
        let (mut changes, mut bytes) = (&self.changes[..], &self.bytes[..]);
        core::iter::from_fn(move || {
            let first = changes.first()?;
            let (mut end, mut new, mut count) = (first.at + first.old, first.new, 1);
            while let Some(next) = changes.get(count).filter(|next| next.at - end < NEAR) {
                (end, new, count) = (next.at + next.old, new + next.new, count + 1);
            }
            let run = Run { old: first.at..end, changes: &changes[..count], new: &bytes[..new] };
            (changes, bytes) = (&changes[count..], &bytes[new..]);
            Some(run)
        })
    }

    /// The bytes that the runs take out and put in, and how many runs there are.
    pub(crate) fn cost(&self) -> (usize, usize) {
        self.runs()
            .fold((0, 0), |(bytes, count), run| (bytes + run.old.len() + run.new_len(), count + 1))
    }

    /// How much longer than at first the text gets, at most, while the changes are made in order.
    pub(crate) fn growth(&self) -> usize {
        let (mut put, mut taken, mut most) = (0_usize, 0, 0);
        for change in &self.changes {
            (put, taken) = (put + change.new, taken + change.old);
            most = most.max(put.saturating_sub(taken));
        }
        most
    }

    /// Where the text is after all changes that was in `range` before, with what the changes
    /// numbered `own` put in at its ends.  What others put in at an end is not part of it.
    pub fn landing(&self, range: Range<usize>, own: Range<usize>) -> Range<usize> {
        let Range { mut start, mut end } = range;
        let (mut put, mut taken) = (0, 0);
        for (number, change) in self.changes.iter().enumerate().take(own.end) {
            let after = change.at + change.old;
            let is_own = number >= own.start;
            let at = change.at + put - taken;
            (put, taken) = (put + change.new, taken + change.old);
            if !is_own {
                if after <= range.start {
                    start = range.start + put - taken;
                } else if change.at < range.start {
                    start = at + change.new;
                }
            }
            let is_at_end = change.old == 0 && change.at == range.end;
            if after <= range.end && (is_own || !is_at_end || range.is_empty()) {
                end = range.end + put - taken;
            } else if after > range.end && change.at < range.end {
                end = at + change.new;
            }
        }
        start..end.max(start)
    }
}

/// Changes that are one for the history.
pub(crate) struct Run<'a> {
    /// What is changed, and what is between that.
    pub old: Range<usize>,
    changes: &'a [Change],
    new: &'a [u8],
}

impl<'a> Run<'a> {
    /// The changes, each with what it puts in.
    pub fn changes(&self) -> impl Iterator<Item = (Change, &'a [u8])> + use<'a> {
        let mut rest = self.new;
        self.changes.iter().map(move |&change| {
            let (new, after) = rest.split_at(change.new);
            rest = after;
            (change, new)
        })
    }

    /// How many bytes are in place of the old ones.
    pub fn new_len(&self) -> usize {
        let taken: usize = self.changes.iter().map(|change| change.old).sum();
        self.old.len() - taken + self.new.len()
    }

    /// What is in place of `old`, the old text.
    pub fn pieces(&self, old: [&'a [u8]; 2]) -> impl Iterator<Item = &'a [u8]> + use<'a> {
        let start = self.old.start;
        let mut last = start;
        self.changes().flat_map(move |(change, new)| {
            let [from, to] = [last - start, change.at - start];
            last = change.at + change.old;
            let middle = old[0].len();
            [
                &old[0][from.min(middle)..to.min(middle)],
                &old[1][from.max(middle) - middle..to.max(middle) - middle],
                new,
            ]
        })
    }
}
