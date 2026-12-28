//! The lines being edited.

use alloc::vec::Vec;
use core::ops::Range;

use crate::Error;

/// The name of a line, which it keeps when it is moved or its text changes.  Once the
/// line is deleted another may get it.
pub type Id = u32;

/// Lines, counted from 1.  An error is that there is no memory, and leaves them as they
/// were.
///
/// The order of the lines is kept with a gap where they last changed, so that a change
/// takes time in proportion to how far it is from the one before.
#[derive(Default)]
pub struct Buffer {
    lines: Vec<Line>,
    /// The names that no line has, with room for all.
    free: Vec<Id>,
    /// The names of the lines in order, but for those at `gap`.
    order: Vec<Id>,
    gap: Range<usize>,
}

#[derive(Default)]
struct Line {
    text: Vec<u8>,
    is_marked: bool,
}

impl Buffer {
    pub fn len(&self) -> usize {
        self.order.len() - self.gap.len()
    }

    /// The name of the line `at`.
    pub fn id(&self, at: usize) -> Id {
        let index = at - 1;
        self.order[if index < self.gap.start { index } else { index + self.gap.len() }]
    }

    /// The text of the line `at`.
    pub fn line(&self, at: usize) -> &[u8] {
        &self.lines[self.id(at) as usize].text
    }

    /// Where the line `id` is, looked for from the line `near` outwards.
    pub fn find(&self, id: Id, near: usize) -> Option<usize> {
        let near = near.clamp(1, self.len().max(1));
        let before = (1..near).rev().map(Some).chain(core::iter::repeat(None));
        let after = (near..=self.len()).map(Some).chain(core::iter::repeat(None));
        after
            .zip(before)
            .take(self.len())
            .flat_map(|(after, before)| [after, before])
            .flatten()
            .find(|&at| self.id(at) == id)
    }

    /// Change the text of the line `at`, and return what it was.
    pub fn replace(&mut self, at: usize, text: Vec<u8>) -> Vec<u8> {
        let id = self.id(at) as usize;
        core::mem::replace(&mut self.lines[id].text, text)
    }

    /// Mark the lines `ids`.
    pub fn mark(&mut self, ids: &[Id]) {
        for &id in ids {
            self.lines[id as usize].is_marked = true;
        }
    }

    /// Take the mark off the line `id`, and return whether it had one.  A deleted line
    /// has none.
    pub fn unmark(&mut self, id: Id) -> bool {
        let line = self.lines.get_mut(id as usize);
        line.is_some_and(|line| core::mem::take(&mut line.is_marked))
    }

    /// Make room for `count` lines more, so that [`insert`](Buffer::insert) works for
    /// each of them.
    pub fn reserve(&mut self, count: usize) -> Result<(), Error> {
        let new = count.saturating_sub(self.free.len());
        self.lines.try_reserve(new)?;
        let names = self.lines.len() + new;
        if Id::try_from(names).is_err() {
            return Err(Error::Command);
        }
        self.free.try_reserve(names - self.free.len())?;
        if self.gap.len() >= count {
            return Ok(());
        }
        let (old, after) = (self.order.len(), self.order.len() - self.gap.end);
        self.order.try_reserve(count.max(old))?;
        self.order.resize(old + count.max(old), 0);
        let end = self.order.len() - after;
        self.order.copy_within(self.gap.end..old, end);
        self.gap.end = end;
        Ok(())
    }

    /// Put a line after the line `at`, or first when that is 0.
    pub fn insert(&mut self, at: usize, text: Vec<u8>) -> Result<(), Error> {
        self.reserve(1)?;
        let line = Line { text, is_marked: false };
        let id = match self.free.pop() {
            Some(id) => {
                self.lines[id as usize] = line;
                id
            }
            None => {
                self.lines.push(line);
                (self.lines.len() - 1) as Id
            }
        };
        self.put(at, id);
        Ok(())
    }

    /// Delete the line `at`.
    pub fn delete(&mut self, at: usize) {
        let id = self.take(at);
        self.lines[id as usize] = Line::default();
        self.free.push(id);
    }

    /// Move the lines `from` to after the line `to`, which is none of them, or first
    /// when that is 0.
    pub fn move_lines(&mut self, from: Range<usize>, to: usize) -> Result<(), Error> {
        let mut ids = Vec::new();
        ids.try_reserve_exact(from.len())?;
        for _ in from.clone() {
            ids.push(self.take(from.start));
        }
        let to = if to < from.start { to } else { to - ids.len() };
        for (count, id) in ids.into_iter().enumerate() {
            self.put(to + count, id);
        }
        Ok(())
    }

    /// Take the line `at` out of the order.
    fn take(&mut self, at: usize) -> Id {
        self.move_gap(at - 1);
        self.gap.end += 1;
        self.order[self.gap.end - 1]
    }

    /// Put the line `id` after the line `at`, where the gap has room.
    fn put(&mut self, at: usize, id: Id) {
        self.move_gap(at);
        self.order[at] = id;
        self.gap.start += 1;
    }

    /// Have the gap start at the index `to`.
    fn move_gap(&mut self, to: usize) {
        let Range { start, end } = self.gap;
        if to < start {
            self.order.copy_within(to..start, end - (start - to));
        } else {
            self.order.copy_within(end..end + (to - start), start);
        }
        self.gap = to..to + (end - start);
    }

    /// Expect each name to be of one line or free, and only lines to have text.
    #[cfg(test)]
    pub fn check(&self) {
        let mut is_seen = alloc::vec![false; self.lines.len()];
        for id in (1..=self.len()).map(|at| self.id(at)).chain(self.free.iter().copied()) {
            assert!(!core::mem::replace(&mut is_seen[id as usize], true));
        }
        assert!(is_seen.iter().all(|&is_seen| is_seen));
        assert!(self.lines.iter().all(|line| !line.is_marked && !line.text.contains(&b'\n')));
        assert!(self.free.iter().all(|&id| self.lines[id as usize].text.is_empty()));
    }
}
