//! What was changed, to be undone and redone.
//!
//! Each change is a record, and the bytes it took out and those it put in are kept one
//! after another.  Undoing only goes back in the records, so it takes no memory here.

use alloc::vec::Vec;

use crate::{Change, NoMemory};

/// A text as it was at one time, for [`Text::mark_saved`](crate::Text::mark_saved).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mark(u64);

/// What a record counts for in the limit, besides its bytes.
pub const RECORD: usize = size_of::<Record>();

pub struct History {
    /// The most that the bytes and the records may take.
    limit: usize,
    records: Vec<Record>,
    bytes: Vec<u8>,
    /// How many of the records are done: those after can be redone.
    done: usize,
    /// How many of the bytes are theirs.
    done_bytes: usize,
    /// The text before the first record.
    oldest: Mark,
    /// The text made last.  Each has a number of its own, which never comes again.
    newest: Mark,
    saved: Option<Mark>,
    group: Group,
}

struct Record {
    change: Change,
    /// The text after it.
    after: Mark,
    /// It is the first of its group.
    is_first: bool,
}

/// What the next change belongs to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Group {
    /// A new group.
    New,
    /// The group that starts with this record.
    Open(usize),
    /// A group that was too large to keep.
    Lost,
}

/// How to make room for a change.
struct Plan {
    /// How many records are to be forgotten, and how many bytes they have.
    records: usize,
    bytes: usize,
    /// Whether the change can be kept then.
    is_kept: bool,
}

impl History {
    pub fn new(limit: usize) -> History {
        History {
            limit,
            records: Vec::new(),
            bytes: Vec::new(),
            done: 0,
            done_bytes: 0,
            oldest: Mark(0),
            newest: Mark(0),
            saved: Some(Mark(0)),
            group: Group::New,
        }
    }

    pub fn limit(&self) -> usize {
        self.limit
    }

    pub fn end_group(&mut self) {
        self.group = Group::New;
    }

    /// Whether the next change goes to a group that can be undone so far.
    pub fn is_open(&self) -> bool {
        matches!(self.group, Group::Open(_))
    }

    /// Whether the group is too large to be undone.
    pub fn is_lost(&self) -> bool {
        self.group == Group::Lost
    }

    /// The text as it is.
    pub fn now(&self) -> Mark {
        self.records[..self.done].last().map_or(self.oldest, |record| record.after)
    }

    pub fn mark_saved(&mut self, mark: Option<Mark>) {
        self.saved = mark;
    }

    pub fn is_saved(&self) -> bool {
        self.saved == Some(self.now())
    }

    /// Forget what could be redone.
    pub fn drop_undone(&mut self) {
        self.records.truncate(self.done);
        self.bytes.truncate(self.done_bytes);
    }

    /// Whether `change` only puts in more just after what its group put in last, and so belongs
    /// to the same record.
    fn is_joined(&self, change: Change) -> bool {
        let last = self.records[..self.done].last().filter(|_| self.is_open());
        change.old == 0 && last.is_some_and(|last| last.change.range().end == change.at)
    }

    /// How to make room for `change`.
    fn plan(&self, change: Change) -> Plan {
        self.plan_for(change.len() + if self.is_joined(change) { 0 } else { RECORD })
    }

    /// How to make room for changes that count for `more`.  When there is too little, a quarter
    /// of the limit is made free, so that this is seldom.  The open group stays whole.
    fn plan_for(&self, more: usize) -> Plan {
        let mut plan = Plan { records: 0, bytes: 0, is_kept: !self.is_lost() };
        let all = self.done_bytes + self.done * RECORD + more;
        if all <= self.limit {
            return plan;
        }
        let end = if let Group::Open(first) = self.group { first } else { self.done };
        let left = |plan: &Plan| all - plan.bytes - plan.records * RECORD;
        while plan.records < end
            && (!self.records[plan.records].is_first || left(&plan) > self.limit / 4 * 3)
        {
            plan.bytes += self.records[plan.records].change.len();
            plan.records += 1;
        }
        plan.is_kept &= left(&plan) <= self.limit;
        plan
    }

    /// Whether `change` could be undone with its group.
    pub fn can_keep(&self, change: Change) -> bool {
        change.len() == 0 || self.plan(change).is_kept
    }

    /// Make room for `change`, so that [`add`](History::add) works.
    pub fn reserve(&mut self, change: Change) -> Result<(), NoMemory> {
        self.reserve_for(self.plan(change), change.len(), 1)
    }

    /// Whether `records` changes, which take out and put in `bytes`, could be undone with the group.
    pub fn can_keep_all(&self, bytes: usize, records: usize) -> bool {
        records == 0 || self.plan_for(bytes + records * RECORD).is_kept
    }

    /// Do as [`reserve`](History::reserve) for so many changes.
    pub fn reserve_all(&mut self, bytes: usize, records: usize) -> Result<(), NoMemory> {
        self.reserve_for(self.plan_for(bytes + records * RECORD), bytes, records)
    }

    fn reserve_for(&mut self, plan: Plan, bytes: usize, records: usize) -> Result<(), NoMemory> {
        if plan.is_kept {
            let bytes = self.done_bytes - plan.bytes + bytes;
            self.bytes.try_reserve(bytes.saturating_sub(self.bytes.len()))?;
            let records = self.done - plan.records + records;
            self.records.try_reserve(records.saturating_sub(self.records.len()))?;
        }
        Ok(())
    }

    /// Forget what could be redone, and as much of the oldest as changes need that were given room
    /// by [`reserve_all`](History::reserve_all).
    pub fn make_room(&mut self, bytes: usize, records: usize) {
        let plan = self.plan_for(bytes + records * RECORD);
        self.drop_undone();
        if plan.is_kept {
            self.forget(plan);
        }
    }

    fn forget(&mut self, plan: Plan) {
        self.oldest =
            self.records.drain(..plan.records).next_back().map_or(self.oldest, |last| last.after);
        self.bytes.drain(..plan.bytes);
        if let Group::Open(first) = &mut self.group {
            *first -= plan.records;
        }
        self.done = self.records.len();
        self.done_bytes = self.bytes.len();
    }

    /// Add a change that has been given room, with the bytes that it takes out and after them those
    /// that it puts in.
    pub fn add<'a>(&mut self, change: Change, bytes: impl Iterator<Item = &'a [u8]>) {
        let plan = self.plan(change);
        let is_joined = self.is_joined(change);
        self.newest.0 += 1;
        let after = self.newest;
        self.drop_undone();
        if !plan.is_kept {
            self.records.clear();
            self.bytes.clear();
            self.oldest = after;
            (self.done, self.done_bytes) = (0, 0);
            self.group = Group::Lost;
            return;
        }
        self.forget(plan);
        let is_first = !self.is_open();
        if is_first {
            self.group = Group::Open(self.records.len());
        }
        bytes.for_each(|bytes| self.bytes.extend_from_slice(bytes));
        match self.records.last_mut() {
            Some(last) if is_joined => {
                last.change.new += change.new;
                last.after = after;
            }
            _ => self.records.push(Record { change, after, is_first }),
        }
        self.done = self.records.len();
        self.done_bytes = self.bytes.len();
    }

    /// The number of records in the group to undo, or with `is_redo` to redo.
    pub fn group(&self, is_redo: bool) -> Option<usize> {
        let is_first = |record: &Record| record.is_first;
        if is_redo {
            let after = self.records.get(self.done + 1..)?;
            Some(1 + after.iter().position(is_first).unwrap_or(after.len()))
        } else {
            Some(self.done - self.records[..self.done].iter().rposition(is_first)?)
        }
    }

    /// Undo the last record that is done, or with `is_redo` do the one after it again:
    /// the change this makes, and the bytes it puts in.
    pub fn step(&mut self, is_redo: bool) -> (Change, &[u8]) {
        if is_redo {
            let change = self.records[self.done].change;
            self.done += 1;
            self.done_bytes += change.len();
            (change, &self.bytes[self.done_bytes - change.new..self.done_bytes])
        } else {
            self.done -= 1;
            let Change { at, old, new } = self.records[self.done].change;
            self.done_bytes -= old + new;
            (Change { at, old: new, new: old }, &self.bytes[self.done_bytes..][..old])
        }
    }

    /// Expect the limit to be kept and the sums to be right.
    #[cfg(test)]
    pub fn check(&self) {
        assert!(self.bytes.len() + self.records.len() * RECORD <= self.limit);
        let sum = |records: &[Record]| records.iter().map(|record| record.change.len()).sum();
        assert_eq!(self.done_bytes, sum(&self.records[..self.done]));
        assert_eq!(self.bytes.len(), sum(&self.records));
        assert!(self.records.first().is_none_or(|record| record.is_first));
        assert!(self.records.get(self.done).is_none_or(|record| record.is_first));
    }
}
