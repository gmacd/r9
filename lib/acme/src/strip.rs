//! Things side by side that share a length of the screen: the windows of a column, from the
//! top, and the columns, from the left.
//!
//! Each has a least size.  When those of all are more than the length, some are out of
//! sight, and [`Strip::turn`] goes on to them.  One can also be shown alone, while the others
//! keep the sizes they come back with.

use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ops::Range;

use edittext::NoMemory;

use crate::look::SIDE_MAX;

/// A thing and its size.
pub struct Slot<T> {
    pub thing: T,
    pub size: i32,
    pub least: i32,
}

pub struct Strip<T> {
    slots: Vec<Slot<T>>,
    /// What there is to share.
    total: i32,
    /// The first that is to be seen, and those that are.
    first: usize,
    shown: Range<usize>,
    is_alone: bool,
    /// One that must be seen after the next fit.
    wanted: Option<usize>,
}

impl<T> Strip<T> {
    pub const fn new() -> Strip<T> {
        Strip { slots: Vec::new(), total: 0, first: 0, shown: 0..0, is_alone: false, wanted: None }
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> {
        self.slots.iter().map(|slot| &slot.thing)
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.slots.iter_mut().map(|slot| &mut slot.thing)
    }

    pub fn slots_mut(&mut self) -> impl Iterator<Item = &mut Slot<T>> {
        self.slots.iter_mut()
    }

    pub fn get_mut(&mut self, at: usize) -> &mut T {
        &mut self.slots[at].thing
    }

    pub fn get(&self, at: usize) -> &T {
        &self.slots[at].thing
    }

    /// Whether all can be seen.
    pub fn is_whole(&self) -> bool {
        self.shown.len() == self.len()
    }

    pub fn is_alone(&self) -> bool {
        self.is_alone
    }

    /// Share `total` among as many as have room.  Sizes keep their proportions, but for
    /// those that would be less than the least.
    pub fn fit(&mut self, total: i32) {
        self.total = total;
        self.shown = 0..0;
        if total <= 0 || self.is_empty() {
            return;
        }
        self.first = self.first.min(self.len() - 1);
        let wanted = self.wanted.take().filter(|&at| at < self.len());
        if self.is_alone && wanted.is_none_or(|at| at == self.first) {
            self.shown = self.first..self.first + 1;
            return;
        }
        self.is_alone = false;
        self.shown = self.run_from(self.first);
        if let Some(at) = wanted.filter(|at| !self.shown.contains(at)) {
            self.shown = self.run_from(at);
        }
        self.first = self.shown.start;
        self.share();
    }

    /// As many as have room, from `first` on, and then before it.
    fn run_from(&self, first: usize) -> Range<usize> {
        let mut run = first..first + 1;
        let mut left = self.total.saturating_sub(self.slots[first].least);
        while let Some(slot) = self.slots.get(run.end).filter(|slot| slot.least <= left) {
            left -= slot.least;
            run.end += 1;
        }
        while run.start > 0 && self.slots[run.start - 1].least <= left {
            run.start -= 1;
            left -= self.slots[run.start].least;
        }
        run
    }

    /// Have the sizes of those that are shown add up to the total.
    fn share(&mut self) {
        let total = self.total;
        let slots = &mut self.slots[self.shown.clone()];
        if let [slot] = slots {
            slot.size = total;
            return;
        }
        for slot in slots.iter_mut() {
            slot.size = slot.size.max(1);
        }
        let sum: i64 = slots.iter().map(|slot| i64::from(slot.size)).sum();
        let (mut before, mut start) = (0, 0);
        for slot in slots.iter_mut() {
            before += i64::from(slot.size);
            let end = (before * i64::from(total) / sum) as i32;
            slot.size = end - start;
            start = end;
        }
        let mut lack = 0;
        let mut take = |slot: &mut Slot<T>| {
            slot.size -= lack;
            lack = (slot.least - slot.size).max(0);
            slot.size += lack;
        };
        slots.iter_mut().for_each(&mut take);
        slots.iter_mut().rev().for_each(&mut take);
    }

    /// Where each is, or `None` for one that is out of sight.
    pub fn for_each(&mut self, mut each: impl FnMut(Option<Range<i32>>, &mut Slot<T>)) {
        let (shown, is_alone, total) = (self.shown.clone(), self.is_alone, self.total);
        let mut start = 0;
        for (at, slot) in self.slots.iter_mut().enumerate() {
            let place = shown.contains(&at).then(|| {
                let end = if is_alone { total } else { start + slot.size };
                core::mem::replace(&mut start, end)..end
            });
            each(place, slot);
        }
    }

    /// Have the one at `at` seen after the next fit.
    pub fn want(&mut self, at: usize) {
        self.wanted = Some(at);
    }

    /// Show the one at `at` alone.
    pub fn set_alone(&mut self, at: usize) {
        (self.first, self.is_alone, self.wanted) = (at, true, None);
    }

    /// Put all in the order that `compare` says, which must not have two be equal.  Each keeps its
    /// size.
    pub fn sort_by(&mut self, mut compare: impl FnMut(&T, &T) -> Ordering) {
        self.slots.sort_unstable_by(|a, b| compare(&a.thing, &b.thing));
    }

    /// The first that is to be seen.
    pub fn first(&self) -> usize {
        self.first
    }

    pub fn set_first(&mut self, first: usize) {
        self.first = first;
    }

    /// Each with its size.
    pub fn sizes(&self) -> impl Iterator<Item = (&T, i32)> {
        self.slots.iter().map(|slot| (&slot.thing, slot.size.clamp(0, SIDE_MAX as i32)))
    }

    /// Put one in after all others, with a size that is shared with them at the next fit.
    pub fn push(&mut self, slot: Slot<T>) -> Result<(), NoMemory> {
        self.reserve()?;
        self.slots.push(slot);
        Ok(())
    }

    /// Bring back what is out of sight: all that have room if one is alone, and else those after
    /// the last that is seen, or the first ones after the end.
    pub fn turn(&mut self) {
        if !core::mem::take(&mut self.is_alone) {
            self.first = if self.shown.end < self.len() { self.shown.end } else { 0 };
        }
    }

    /// Have the one at `at` be `by` larger, or as much as leaves the others their least.  Those
    /// after it give first, and the nearest first.
    pub fn grow(&mut self, at: usize, by: i32) {
        if self.is_alone || !self.shown.contains(&at) {
            return;
        }
        let mut left = by;
        for other in (at + 1..self.shown.end).chain((self.shown.start..at).rev()) {
            let slot = &mut self.slots[other];
            let given = (slot.size - slot.least).clamp(0, left);
            slot.size -= given;
            left -= given;
        }
        self.slots[at].size += by - left;
    }

    /// Have room for one more, so that the next time one is put in needs no memory.
    pub fn reserve(&mut self) -> Result<(), NoMemory> {
        Ok(self.slots.try_reserve(1)?)
    }

    /// Put `thing` in after the one that can give most, which `gift` tells and which gives
    /// that.
    pub fn divide(&mut self, thing: T, least: i32, gift: impl Fn(&Slot<T>) -> i32) {
        self.show_all();
        let best = self.shown.clone().max_by_key(|&at| (gift(&self.slots[at]), usize::MAX - at));
        let Some(at) = best else {
            let size = self.total.max(1);
            return self.insert(self.len(), Slot { thing, size, least });
        };
        let size = gift(&self.slots[at]);
        self.slots[at].size -= size;
        self.insert(at + 1, Slot { thing, size, least });
    }

    /// Put `slot` in at the place `at` of the length.  The one that is there keeps what is
    /// before that place, but one whose first pixels are there, no more than its least, goes after
    /// `slot` and shares its room with it.
    pub fn drop_at(&mut self, at: i32, slot: Slot<T>) {
        self.show_all();
        let mut start = 0;
        for other in self.shown.clone() {
            let there = &mut self.slots[other];
            let size = there.size;
            if at < start + there.least {
                there.size = size / 2;
                return self.insert(other, Slot { size: size - size / 2, ..slot });
            }
            if at < start + size || other + 1 == self.shown.end {
                there.size = (at - start).min(size);
                let size = size - there.size;
                return self.insert(other + 1, Slot { size, ..slot });
            }
            start += size;
        }
        self.insert(self.len(), Slot { size: self.total.max(1), ..slot });
    }

    /// Have none be alone, and the sizes be those on the screen.
    pub fn show_all(&mut self) {
        self.is_alone = false;
        self.fit(self.total);
    }

    fn insert(&mut self, at: usize, slot: Slot<T>) {
        self.slots.insert(at, slot);
        self.want(at);
    }

    /// Take the one at `at` out.  The one before it gets its room, or else the one after it.
    pub fn remove(&mut self, at: usize) -> Slot<T> {
        let slot = self.slots.remove(at);
        self.wanted = None;
        self.is_alone &= at != self.first;
        if at < self.first {
            self.first -= 1;
        }
        if let Some(neighbour) = self.slots.get_mut(at.saturating_sub(1)) {
            neighbour.size = neighbour.size.saturating_add(slot.size);
        }
        self.fit(self.total);
        slot
    }
}
