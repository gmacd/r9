//! What was changed, to be undone and redone.
//!
//! Each change is a record, and the bytes it took out and those it put in are kept one
//! after another.  Undoing only goes back in the records, so it takes no memory here.

use alloc::vec::Vec;

use crate::{Change, NoMemory};

/// What a record counts for in the limit, besides its bytes.
pub const RECORD: usize = size_of::<Record>();

pub struct History {
    /// The most that [`used`](History::used) may be.
    limit: usize,
    records: Vec<Record>,
    bytes: Vec<u8>,
    /// How many of the records are done: those after can be redone.
    done: usize,
    /// How many of the bytes are theirs.
    done_bytes: usize,
    /// How many changes came before the first record.
    forgotten: usize,
    /// How many changes there were when the text was saved, unless they can't come back.
    saved: Option<usize>,
    group: Group,
}

struct Record {
    change: Change,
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
            forgotten: 0,
            saved: Some(0),
            group: Group::New,
        }
    }

    pub fn end_group(&mut self) {
        self.group = Group::New;
    }

    pub fn mark_saved(&mut self) {
        self.end_group();
        self.saved = Some(self.forgotten + self.done);
    }

    pub fn is_saved(&self) -> bool {
        self.saved == Some(self.forgotten + self.done)
    }

    /// How to make room for a change with `len` bytes.  When there is too little, a quarter
    /// of the limit is made free, so that this is seldom.  The open group stays whole.
    fn plan(&self, len: usize) -> Plan {
        let mut plan = Plan { records: 0, bytes: 0, is_kept: self.group != Group::Lost };
        let all = (self.done_bytes + self.done * RECORD).saturating_add(len + RECORD);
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

    /// Make room for a change with `len` bytes, so that [`add`](History::add) works.
    pub fn reserve(&mut self, len: usize) -> Result<(), NoMemory> {
        let plan = self.plan(len);
        if plan.is_kept {
            let bytes = self.done_bytes - plan.bytes + len;
            self.bytes.try_reserve(bytes.saturating_sub(self.bytes.len()))?;
            let records = self.done - plan.records + 1;
            self.records.try_reserve(records.saturating_sub(self.records.len()))?;
        }
        Ok(())
    }

    /// Add a change that has been given room, which takes out `old` and puts in `new`.
    pub fn add(&mut self, change: Change, old: [&[u8]; 2], new: &[u8]) {
        let plan = self.plan(change.len());
        if self.saved.is_some_and(|saved| saved > self.forgotten + self.done) {
            self.saved = None;
        }
        self.records.truncate(self.done);
        self.bytes.truncate(self.done_bytes);
        if !plan.is_kept {
            self.records.clear();
            self.bytes.clear();
            self.forgotten += self.done + 1;
            (self.done, self.done_bytes) = (0, 0);
            self.group = Group::Lost;
            return;
        }
        self.records.drain(..plan.records);
        self.bytes.drain(..plan.bytes);
        self.forgotten += plan.records;
        let is_first = match &mut self.group {
            Group::Open(first) => {
                *first -= plan.records;
                false
            }
            _ => {
                self.group = Group::Open(self.records.len());
                true
            }
        };
        for bytes in [old[0], old[1], new] {
            self.bytes.extend_from_slice(bytes);
        }
        match self.records.last_mut() {
            Some(last) if !is_first && change.old == 0 && change.at == last.change.range().end => {
                last.change.new += change.new;
            }
            _ => self.records.push(Record { change, is_first }),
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
        self.end_group();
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
