//! A disk in memory that a test can look at, and have fail, while a file system uses it.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use diskfs::{BLOCK, Block, By, Device, Finding, Fs};

/// The error of a disk that fails.
pub const ERR_DISK: &str = "disk error";

/// The blocks of a disk of a test that is not about its size.
pub const BLOCKS: u32 = 20_000;

/// The blocks that are not zeros, and how many reads and writes will succeed.
pub struct State {
    blocks: BTreeMap<u32, Box<Block>>,
    count: u32,
    pub reads_left: usize,
    pub writes_left: usize,
}

/// A handle to the disk: each copy is one to the same.
#[derive(Clone)]
pub struct Disk(pub Rc<RefCell<State>>);

impl Disk {
    /// A disk with an empty file system.
    pub fn formatted(count: u32) -> Disk {
        let state = State {
            blocks: BTreeMap::new(),
            count,
            reads_left: usize::MAX,
            writes_left: usize::MAX,
        };
        let mut disk = Disk(Rc::new(RefCell::new(state)));
        diskfs::format(&mut disk, By { uid: "none", time: 0 }).unwrap();
        disk
    }

    pub fn mount(&self) -> Fs<Disk> {
        Fs::mount(self.clone()).unwrap()
    }

    /// Have every read and write succeed again.
    pub fn mend(&self) {
        let mut state = self.0.borrow_mut();
        (state.reads_left, state.writes_left) = (usize::MAX, usize::MAX);
    }

    /// What a check finds wrong, and how many files and directories there are.
    pub fn check(&mut self) -> (Vec<Finding>, u32) {
        let mut scratch = vec![0; diskfs::scratch_len(self).unwrap()];
        let mut found = Vec::new();
        let summary = diskfs::check(self, &mut scratch, |finding| found.push(finding)).unwrap();
        (found, summary.files + summary.dirs)
    }

    pub fn repair(&mut self) {
        let mut scratch = vec![0; diskfs::scratch_len(self).unwrap()];
        diskfs::repair(self, &mut scratch, |_| ()).unwrap();
    }
}

impl Device for Disk {
    fn count(&self) -> u32 {
        self.0.borrow().count
    }

    fn read(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str> {
        let mut state = self.0.borrow_mut();
        state.reads_left = state.reads_left.checked_sub(1).ok_or(ERR_DISK)?;
        match state.blocks.get(&block) {
            Some(from) => data.copy_from_slice(&from[..]),
            None => data.fill(0),
        }
        Ok(())
    }

    fn write(&mut self, block: u32, data: &Block) -> Result<(), &'static str> {
        let mut state = self.0.borrow_mut();
        state.writes_left = state.writes_left.checked_sub(1).ok_or(ERR_DISK)?;
        if *data == [0; BLOCK] {
            state.blocks.remove(&block);
        } else {
            state.blocks.insert(block, Box::new(*data));
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), &'static str> {
        Ok(())
    }
}
