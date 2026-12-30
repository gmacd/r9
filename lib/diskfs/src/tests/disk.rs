//! A disk in memory, which keeps only the blocks that are not zeros.

use std::collections::BTreeSet;
use std::rc::Rc;

use super::*;

pub(super) const ERR_DISK: &str = "disk error";

/// A write that was made.
pub(super) type Write = (u32, Rc<Block>);

#[derive(Clone)]
pub(super) struct Disk {
    blocks: BTreeMap<u32, Rc<Block>>,
    pub(super) count: u32,
    /// The writes, when they are noted.
    pub(super) log: Option<Vec<Write>>,
    /// How many writes will succeed.
    pub(super) writes_left: usize,
    /// How many reads there may be: one more fails the test.
    pub(super) reads_left: u64,
    /// The blocks that can't be read, but for a part that is wrong, and whether a flush fails.
    pub(super) failing: BTreeSet<u32>,
    pub(super) is_flush_failing: bool,
}

impl Disk {
    pub(super) fn new(count: u32) -> Disk {
        Disk {
            blocks: BTreeMap::new(),
            count,
            log: None,
            writes_left: usize::MAX,
            reads_left: u64::MAX,
            failing: BTreeSet::new(),
            is_flush_failing: false,
        }
    }

    pub(super) fn set(&mut self, (at, data): &Write) {
        if **data == [0; BLOCK] {
            self.blocks.remove(at);
        } else {
            self.blocks.insert(*at, data.clone());
        }
    }

    pub(super) fn block(&self, at: u32) -> Block {
        self.blocks.get(&at).map_or([0; BLOCK], |data| **data)
    }

    /// Change the block `at`.
    pub(super) fn change(&mut self, at: u32, f: impl FnOnce(&mut Block)) {
        let mut data = self.block(at);
        f(&mut data);
        self.set(&(at, Rc::new(data)));
    }

    /// Whether the blocks are those of `other`.
    pub(super) fn is_like(&self, other: &Disk) -> bool {
        self.blocks == other.blocks
    }
}

impl Device for Disk {
    fn count(&self) -> u32 {
        self.count
    }

    fn read(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str> {
        assert!(block < self.count, "read of block {block} of {}", self.count);
        self.reads_left = self.reads_left.checked_sub(1).expect("not so many reads");
        if self.failing.contains(&block) {
            data[..SECTOR].fill(0xee);
            return Err(ERR_DISK);
        }
        match self.blocks.get(&block) {
            Some(from) => data.copy_from_slice(&from[..]),
            None => data.fill(0),
        }
        Ok(())
    }

    fn write(&mut self, block: u32, data: &Block) -> Result<(), &'static str> {
        assert!(0 < block && block < self.count, "write of block {block} of {}", self.count);
        self.writes_left = self.writes_left.checked_sub(1).ok_or(ERR_DISK)?;
        let write = (block, Rc::new(*data));
        self.set(&write);
        if let Some(log) = &mut self.log {
            log.push(write);
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), &'static str> {
        if self.is_flush_failing { Err(ERR_DISK) } else { Ok(()) }
    }
}
