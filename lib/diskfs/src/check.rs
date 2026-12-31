//! What is wrong with a file system that was not left in order, and what of that can be
//! put right.

use core::fmt;

use crate::fs::read_layout;
use crate::layout::*;
use crate::{ASIDE, BLOCK, Block, Device, ERR_DAMAGED, ERR_SCRATCH, unfinished};

/// One thing that is wrong.  Files are given by the number of their inode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Finding {
    /// A block is marked as used, and nothing has it.  It is freed.
    UnusedBlock { block: u32 },
    /// No directory has the file.  It is removed.
    LostFile { ino: u32 },
    /// Pointers lead past the end of the file.  They are cleared.
    PastEnd { ino: u32 },
    /// A file has a block that is marked as free.  It is marked as used.  No crash does
    /// this.
    UnmarkedBlock { block: u32 },
    /// A superblock is not right.  It is written from the other.  Of crashes only one in
    /// formatting or a repair does this.
    Superblock { block: u32 },
    /// The bytes of the inode are not one, or the root's are not a root's.
    BadInode { ino: u32 },
    /// A pointer of the file is to a block that no file can have.
    BadPointer { ino: u32, block: u32 },
    /// The file has a block that another has too, or has it twice.
    SharedBlock { ino: u32, block: u32 },
    /// A slot of the directory is neither free nor an entry.
    BadEntry { ino: u32 },
    /// The directory `dir` names the inode, which is no file, or one that belongs to
    /// another directory.
    WrongEntry { dir: u32, ino: u32 },
    /// The file has a second name.
    TwoNames { ino: u32 },
    /// No path from the root leads to the file, and it is or is in a directory with
    /// files.
    CutOff { ino: u32 },
}

impl Finding {
    /// Whether [`repair`] can put it right without a loss: the first five can.
    pub fn is_repairable(&self) -> bool {
        matches!(
            self,
            Finding::UnusedBlock { .. }
                | Finding::LostFile { .. }
                | Finding::PastEnd { .. }
                | Finding::UnmarkedBlock { .. }
                | Finding::Superblock { .. }
        )
    }
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Finding::UnusedBlock { block } => write!(f, "block {block}: in use by nothing"),
            Finding::LostFile { ino } => write!(f, "file {ino}: in no directory"),
            Finding::PastEnd { ino } => write!(f, "file {ino}: blocks past its end"),
            Finding::UnmarkedBlock { block } => write!(f, "block {block}: in use but marked free"),
            Finding::Superblock { block } => write!(f, "block {block}: bad superblock"),
            Finding::BadInode { ino } => write!(f, "file {ino}: bad inode"),
            Finding::BadPointer { ino, block } => write!(f, "file {ino}: no such block {block}"),
            Finding::SharedBlock { ino, block } => {
                write!(f, "file {ino}: block {block} is in use already")
            }
            Finding::BadEntry { ino } => write!(f, "directory {ino}: bad entry"),
            Finding::WrongEntry { dir, ino } => {
                write!(f, "directory {dir}: file {ino} is not one of its files")
            }
            Finding::TwoNames { ino } => write!(f, "file {ino}: has two names"),
            Finding::CutOff { ino } => write!(f, "file {ino}: not reached from the root"),
        }
    }
}

/// How many directories an [`Aside`] knows by their numbers.
const ASIDE_DIRS: usize = 8;

/// The directories that have a name with [`ASIDE`] at the end, for
/// [`Fs::settle`](crate::Fs::settle).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Aside {
    dirs: [u32; ASIDE_DIRS],
    count: usize,
}

impl Aside {
    fn add(&mut self, dir: u32) {
        if self.dirs().is_none_or(|dirs| !dirs.contains(&dir)) {
            if let Some(room) = self.dirs.get_mut(self.count) {
                *room = dir;
            }
            self.count += 1;
        }
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Their inodes, or `None` when there are too many to know.
    pub(crate) fn dirs(&self) -> Option<&[u32]> {
        self.dirs.get(..self.count)
    }
}

/// What a file system holds, and how much is wrong with it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Summary {
    /// The files that are not directories.
    pub files: u32,
    /// The directories.
    pub dirs: u32,
    /// The blocks that no file has.
    pub free_blocks: u32,
    /// The findings [`repair`] can put right, or has.
    pub repairable: u32,
    /// The other findings.
    pub damage: u32,
    /// Where names have [`ASIDE`] at their end.
    pub aside: Aside,
}

/// The bytes of memory that a check of `dev` needs: a bit for each block, a byte for
/// each inode, and two blocks of pointers.
pub fn scratch_len<D: Device>(dev: &mut D) -> Result<usize, &'static str> {
    let (layout, _) = read_layout(dev)?;
    Ok(2 * BLOCK + layout.blocks.div_ceil(8) as usize + layout.inodes as usize)
}

/// Look over the file system on `dev`, tell `report` all that is wrong, and change
/// nothing.  Fails when there is no superblock, or the device does.
///
/// Whatever is on the disk, this ends, after a number of reads that the size of the disk
/// bounds: no block is followed twice, and no number from the disk is used before its range
/// is looked at.  It does not look for two files with one name in a directory, which no
/// crash leaves.
pub fn check<D: Device>(
    dev: &mut D,
    scratch: &mut [u8],
    mut report: impl FnMut(Finding),
) -> Result<Summary, &'static str> {
    run(dev, scratch, false, &mut report)
}

/// Put right all that is wrong with the file system on `dev`, and tell `report` what
/// that was.  When some of it cannot be, that is an error, and nothing is changed.  A
/// repair that is cut short can be done again.
pub fn repair<D: Device>(
    dev: &mut D,
    scratch: &mut [u8],
    mut report: impl FnMut(Finding),
) -> Result<Summary, &'static str> {
    let summary = run(dev, scratch, false, &mut report)?;
    if summary.damage > 0 {
        return Err(ERR_DAMAGED);
    }
    if summary.repairable > 0 {
        run(dev, scratch, true, &mut |_| ())?;
        dev.flush()?;
    }
    Ok(summary)
}

/// The inode is of a file.
const USED: u8 = 1;
/// The inode is of a directory.
const DIR: u8 = 2;
/// The directory has files.
const FULL: u8 = 4;
/// The directory that the inode says it is in has it.
const NAMED: u8 = 8;
/// The inode is on the path that is being followed.
const ON_PATH: u8 = 16;
/// A path leads from the root to the inode.
const REACHED: u8 = 32;
/// No path does.
const APART: u8 = 64;
/// The file is lost, and its blocks are nobody's.
const LOST: u8 = 128;

struct Checker<'a, D> {
    dev: &'a mut D,
    layout: Layout,
    /// A bit for each block that something has.
    owned: &'a mut [u8],
    /// The bits above for each inode.
    marks: &'a mut [u8],
    /// The blocks of pointers that are being followed, by how many blocks of them are on
    /// the way after each.
    tables: [&'a mut Block; 2],
    is_repair: bool,
    /// Whether the walk is one for the names in directories, which reports nothing
    /// about the blocks.
    is_for_names: bool,
    report: &'a mut dyn FnMut(Finding),
    summary: Summary,
}

fn run<D: Device>(
    dev: &mut D,
    scratch: &mut [u8],
    is_repair: bool,
    report: &mut dyn FnMut(Finding),
) -> Result<Summary, &'static str> {
    let (layout, supers) = read_layout(dev)?;
    let (outer, scratch) = scratch.split_first_chunk_mut().ok_or(ERR_SCRATCH)?;
    let (inner, scratch) = scratch.split_first_chunk_mut().ok_or(ERR_SCRATCH)?;
    let (owned, marks) =
        scratch.split_at_mut_checked(layout.blocks.div_ceil(8) as usize).ok_or(ERR_SCRATCH)?;
    let marks = marks.get_mut(..layout.inodes as usize).ok_or(ERR_SCRATCH)?;
    owned.fill(0);
    marks.fill(0);
    let mut checker = Checker {
        dev,
        layout,
        owned,
        marks,
        tables: [inner, outer],
        is_repair,
        is_for_names: true,
        report,
        summary: Summary::default(),
    };
    for (at, is_good) in [SUPER, layout.copy()].into_iter().zip(supers) {
        if !is_good {
            checker.look_at_superblock(at)?;
        }
    }
    checker.look_at_inodes()?;
    checker.walk_files(DIR)?;
    checker.reach_files()?;
    checker.owned.fill(0);
    checker.is_for_names = false;
    checker.walk_files(USED)?;
    checker.compare_bitmap()?;
    Ok(checker.summary)
}

impl<D: Device> Checker<'_, D> {
    fn found(&mut self, finding: Finding) {
        if finding.is_repairable() {
            self.summary.repairable += 1;
        } else {
            self.summary.damage += 1;
        }
        (self.report)(finding);
    }

    /// Write a block when this is a repair.
    fn mend(&mut self, at: u32, data: &Block) -> Result<(), &'static str> {
        if self.is_repair { self.dev.write(at, data) } else { Ok(()) }
    }

    #[inline(never)]
    fn read_inode(&mut self, ino: u32) -> Result<Inode, &'static str> {
        let (at, start) = self.layout.inode_place(ino);
        let mut block = [0; BLOCK];
        self.dev.read(at, &mut block)?;
        Inode::decode(&block[start..start + INODE_LEN], &self.layout)
    }

    #[inline(never)]
    fn look_at_superblock(&mut self, at: u32) -> Result<(), &'static str> {
        self.found(Finding::Superblock { block: at });
        let mut block = [0; BLOCK];
        self.layout.encode_to(&mut block);
        self.mend(at, &block)
    }

    #[inline(never)]
    fn mend_inode(&mut self, ino: u32, inode: &Inode) -> Result<(), &'static str> {
        let (at, start) = self.layout.inode_place(ino);
        let mut block = [0; BLOCK];
        self.dev.read(at, &mut block)?;
        inode.encode(&mut block[start..start + INODE_LEN]);
        self.mend(at, &block)
    }

    /// Note which inodes are used, and which are of directories.
    #[inline(never)]
    fn look_at_inodes(&mut self) -> Result<(), &'static str> {
        let layout = self.layout;
        let mut block = [0; BLOCK];
        for ino in ROOT_INO..layout.inodes {
            let (at, start) = layout.inode_place(ino);
            if ino == ROOT_INO || start == 0 {
                self.dev.read(at, &mut block)?;
            }
            let inode = Inode::decode(&block[start..start + INODE_LEN], &layout);
            let is_good = match inode {
                Ok(inode) if ino == ROOT_INO => {
                    inode.is_used
                        && inode.is_dir()
                        && inode.generation == 0
                        && inode.parent == ROOT_INO
                }
                Ok(_) => true,
                Err(_) => false,
            };
            if !is_good {
                self.found(Finding::BadInode { ino });
            }
            if let Ok(inode) = inode
                && inode.is_used
            {
                self.marks[ino as usize] = if inode.is_dir() { USED | DIR } else { USED };
            }
        }
        Ok(())
    }

    /// Follow the pointers of all files with one of the marks `kind` that are not lost.
    fn walk_files(&mut self, kind: u8) -> Result<(), &'static str> {
        for ino in ROOT_INO..self.layout.inodes {
            let marks = self.marks[ino as usize];
            if marks & kind == 0 || marks & LOST != 0 {
                continue;
            }
            let mut inode = self.read_inode(ino)?;
            let end = blocks_in(inode.length);
            let mut is_past = false;
            for (index, block) in inode.pointers.iter_mut().enumerate() {
                let (base, depth) = pointer_place(index);
                if base >= end {
                    is_past |= *block != 0;
                    *block = 0;
                } else {
                    self.walk_blocks(ino, *block, depth, base, end)?;
                }
            }
            if self.is_for_names {
                continue;
            }
            if is_past {
                self.found(Finding::PastEnd { ino });
                self.mend_inode(ino, &inode)?;
            }
            if inode.is_dir() {
                self.summary.dirs += 1;
            } else {
                self.summary.files += 1;
            }
        }
        Ok(())
    }

    /// Follow a pointer of the file `ino`, which leads to its blocks from `base` through
    /// `depth` blocks of pointers.  No block is followed twice.
    fn walk_blocks(
        &mut self,
        ino: u32,
        block: u32,
        depth: u32,
        base: u32,
        end: u32,
    ) -> Result<(), &'static str> {
        if block == 0 {
            return Ok(());
        }
        let bit = 1 << (block % 8);
        if !self.layout.is_data(block) {
            self.found_block(Finding::BadPointer { ino, block });
            return Ok(());
        }
        if self.owned[block as usize / 8] & bit != 0 {
            self.found_block(Finding::SharedBlock { ino, block });
            return Ok(());
        }
        self.owned[block as usize / 8] |= bit;
        if depth == 0 {
            return if self.is_for_names { self.look_at_entries(ino, block) } else { Ok(()) };
        }
        let step = FANOUT.pow(depth - 1);
        let level = depth as usize - 1;
        self.dev.read(block, self.tables[level])?;
        let mut is_past = false;
        for index in 0..FANOUT {
            let next = pointer(self.tables[level], index);
            if base + index * step < end {
                self.walk_blocks(ino, next, depth - 1, base + index * step, end)?;
            } else if next != 0 {
                is_past = true;
                set_pointer(self.tables[level], index, 0);
            }
        }
        if is_past && !self.is_for_names {
            self.found(Finding::PastEnd { ino });
            if self.is_repair {
                self.dev.write(block, self.tables[level])?;
            }
        }
        Ok(())
    }

    /// Report what is wrong with a block, unless a later walk will.
    fn found_block(&mut self, finding: Finding) {
        if !self.is_for_names {
            self.found(finding);
        }
    }

    /// Note which files the block `block` of the directory `dir` names.
    #[inline(never)]
    fn look_at_entries(&mut self, dir: u32, block: u32) -> Result<(), &'static str> {
        let mut data = [0; BLOCK];
        self.dev.read(block, &mut data)?;
        for slot in 0..SLOTS {
            let entry = match Entry::decode(&data, slot, &self.layout) {
                Ok(Some(entry)) => entry,
                Ok(None) => continue,
                Err(_) => {
                    self.found(Finding::BadEntry { ino: dir });
                    continue;
                }
            };
            self.marks[dir as usize] |= FULL;
            if entry.name().ends_with(ASIDE) || unfinished(entry.name()).is_some() {
                self.summary.aside.add(dir);
            }
            let ino = entry.ino;
            let marks = self.marks[ino as usize];
            if marks & USED == 0 || self.read_inode(ino)?.parent != dir {
                self.found(Finding::WrongEntry { dir, ino });
            } else if marks & NAMED != 0 || ino == ROOT_INO {
                self.found(Finding::TwoNames { ino });
            } else {
                self.marks[ino as usize] |= NAMED;
            }
        }
        Ok(())
    }

    /// Find the files that no path from the root leads to, and free the lost ones.
    fn reach_files(&mut self) -> Result<(), &'static str> {
        self.marks[ROOT_INO as usize] |= REACHED;
        for ino in ROOT_INO..self.layout.inodes {
            if self.marks[ino as usize] & USED == 0 {
                continue;
            }
            self.follow_up(ino)?;
            let marks = self.marks[ino as usize];
            if marks & REACHED != 0 {
                continue;
            }
            if marks & (NAMED | FULL) != 0 {
                self.found(Finding::CutOff { ino });
                continue;
            }
            self.found(Finding::LostFile { ino });
            self.marks[ino as usize] |= LOST;
            let generation = self.read_inode(ino)?.generation;
            self.mend_inode(ino, &Inode::free(generation))?;
        }
        Ok(())
    }

    /// Mark the file `ino` and all the directories above it as reached from the root or
    /// apart from it.
    fn follow_up(&mut self, ino: u32) -> Result<(), &'static str> {
        let mut at = ino;
        while self.marks[at as usize] & (NAMED | ON_PATH | REACHED | APART) == NAMED {
            self.marks[at as usize] |= ON_PATH;
            at = self.read_inode(at)?.parent;
        }
        let end = if self.marks[at as usize] & REACHED != 0 { REACHED } else { APART };
        self.marks[at as usize] |= end;
        at = ino;
        while self.marks[at as usize] & ON_PATH != 0 {
            self.marks[at as usize] ^= ON_PATH;
            self.marks[at as usize] |= end;
            at = self.read_inode(at)?.parent;
        }
        Ok(())
    }

    /// Compare the bitmap with the blocks the files have.
    #[inline(never)]
    fn compare_bitmap(&mut self) -> Result<(), &'static str> {
        for at in BITMAP..self.layout.table {
            let mut bits = [0; BLOCK];
            self.dev.read(at, &mut bits)?;
            let mut is_wrong = false;
            let first = (at - BITMAP) * BITS;
            for bit in 0..BITS.min(self.layout.blocks - first) {
                let block = first + bit;
                let (index, mask) = (bit as usize / 8, 1 << (bit % 8));
                let is_data = self.layout.is_data(block);
                let is_owned = self.owned[block as usize / 8] & 1 << (block % 8) != 0;
                self.summary.free_blocks += (is_data && !is_owned) as u32;
                let is_marked = bits[index] & mask != 0;
                if is_marked == (is_owned || !is_data) {
                    continue;
                }
                is_wrong = true;
                bits[index] ^= mask;
                self.found(if is_marked {
                    Finding::UnusedBlock { block }
                } else {
                    Finding::UnmarkedBlock { block }
                });
            }
            if is_wrong {
                self.mend(at, &bits)?;
            }
        }
        Ok(())
    }
}
