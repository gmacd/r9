//! A file system on a disk, or anything else that reads and writes blocks.  It
//! makes no system call and takes no memory: the blocks come from a [`Device`],
//! the time and the user of a change from its caller as a [`By`], and
//! [`check`] is given the memory it works in.
//!
//! [`format`](format()) makes an empty file system, [`Fs`] uses one, and [`check`] and
//! [`repair`] look one over that was not left in order.  An [`Fs`] is a
//! [`Tree`](fileserver::Tree), which the `fileserver` crate serves.  It reads the same few blocks
//! for each request, so a slow device is put into a [`Cache`].
//!
//! # The disk
//!
//! Numbers are little-endian, and blocks have [`BLOCK`] bytes.  The size of the disk
//! decides where all is, see [`Layout`].
//!
//! | blocks | what is there |
//! |---|---|
//! | 0 | nothing of the file system's: a boot block or partition table may be |
//! | 1 | the superblock |
//! | 2 | the bitmap, a bit for each block, lowest first, that is 1 when the block is in use |
//! | `table` | the inodes, 16 to a block, one for each [`BLOCKS_PER_INODE`] blocks |
//! | `data` | the blocks of the files |
//! | the last | a copy of the superblock |
//!
//! | superblock | |
//! |---|---|
//! | 0 | `r9diskfs` |
//! | 8, 12 | the version of the format, 2, and the bytes of a block |
//! | 16, 20 | how many blocks and inodes there are |
//! | 24, 28, 32 | the first block of the bitmap, of the inodes and of the data |
//! | 36 | the FNV-1a hash of the bytes before |
//!
//! | inode | |
//! |---|---|
//! | 0 | the mode, as in a stat record |
//! | 4 | the generation, how often the inode has been given to a new file |
//! | 8 | the version of the file's qid |
//! | 12 | 1 when a file has the inode, and 0 when it is free: then only the generation counts |
//! | 16, 20 | atime and mtime |
//! | 24 | the length, in eight bytes |
//! | 32 | the inode of the directory the file is in; the root's is itself |
//! | 36, 64, 92 | uid, gid and muid, each a byte of length and [`OWNER_MAX`] of text |
//! | 120 | the numbers of the first twelve blocks |
//! | 168 | the number of a block with the numbers of the next 1024 |
//! | 172 | the number of a block with the numbers of 1024 blocks like that one |
//!
//! The number 0 stands for a block of zeros that is not there.  Inode 0 is not used
//! and inode 1 is the root.  The path of a qid is the generation in the high half and
//! the inode in the low one, so it is given again only after 2^32 files in one inode.
//!
//! A directory is a file of whole blocks, each with 8 slots of [`SECTOR`] bytes: the inode
//! in four, 0 when the slot is free, the length of the name in one, and up to
//! [`NAME_MAX`] of name.  So no entry is in two sectors, and neither is an inode.
//!
//! The superblock changes only when a disk is formatted or repaired.  Formatting wipes
//! both, writes all else, then the copy, and the first one last, so a crash
//! leaves no file system or a whole one.  The first counts when it is good, and else
//! the copy, which is looked for in the last block of the device: a disk moved to a
//! larger device needs its first.
//!
//! # A crash
//!
//! There is no journal.  A device must write each sector of a block whole or not at all, in
//! any order, and must not let a write of a block overtake one before it.  Every operation
//! makes its writes in the order below, so that after a cut between any two of them or in one:
//!
//! 1. [`repair`] puts the file system in order, and finds only three things wrong:
//!    blocks in use that nothing has, files that no directory has, and pointers past
//!    the end of a file.
//! 2. A file that no operation was changing is whole and where it was.
//! 3. No block is in two files, and no directory has a file that was not written.
//!
//! | operation | writes, in order |
//! |---|---|
//! | write | bitmap, data, pointer blocks from the lowest up, inode |
//! | create | the file's inode; the directory's slot, as a write is; the directory's inode |
//! | shorten | inode, pointer blocks from the highest down, bitmap |
//! | lengthen | zeros after the old end in its block, inode |
//! | remove | the directory's slot; the file as if shortened to nothing, with its inode freed; the directory's inode |
//! | wstat | the inode, as when shortened or lengthened; for a new name the directory's slot, and the directory's inode |
//! | give | each block of the inode table that has an inode to change |
//!
//! - A block is marked before a pointer to it is written, and unmarked after the last
//!   pointer to it is gone.  So a block that anything points to is marked, nobody else
//!   is given it, and a cut leaves at worst one that is marked for nothing.
//! - A new block is written whole before the pointer to it, so nobody reads what a
//!   removed file left there.
//! - An inode is written before the slot that names it and freed after the slot is
//!   cleared.  A cut leaves at worst an inode without a name.
//! - The length of a file that grows is written last, in the write that has its
//!   topmost pointers.  Before that, what is new is past the end, where nobody reads.
//! - Files share a block only in the inode table and in a directory.  Such a block is
//!   written with nothing changed but the one inode or slot, which is in one sector.  Only `give`
//!   changes more inodes of a block, of which any may be missing after a cut.
//! - The marks and the pointers of one write may be in several sectors.  Each counts for
//!   itself, so any of them may be missing after a cut.
//!
//! What a write or a change of length was doing when it was cut may be half done: each
//! sector it wrote over has the old bytes or the new.  A file that was to grow has its old
//! length or all of the new bytes.  A wstat that renames may have changed all
//! but the name.
//!
//! After a crash the disk must be repaired before it is written to again.  What is past
//! the end of a file could else come back when it grows, though never another file's.
//! When the device fails to write, or to read what is needed to finish or undo a change,
//! [`Fs`] writes nothing more: the disk is as after a crash.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod cache;
mod check;
mod file;
mod fs;
mod layout;
mod tree;

#[cfg(test)]
mod tests;

pub use cache::{CACHE_MAX, Cache};
pub use check::{Aside, Finding, Summary, check, repair, scratch_len};
pub use fileserver::{By, ERR_GONE, Id};
pub use fs::{
    ERR_NAMES, ERR_NO_ROOM, ERR_NOT_GIVEN, ERR_NOT_OWNER, ERR_TWO_NAMES, Fs, HandOver, NOPEN, ROOT,
    Settled, format,
};
pub use layout::{BLOCKS_MIN, BLOCKS_PER_INODE, FILE_MAX, Layout, NAME_MAX, OWNER_MAX};

/// What the name of a file has at its end while another takes its place, as `libr9` does it.  The
/// file gets its name back from [`Fs::settle`] when that was cut short.
pub const ASIDE: &str = ".~old";

/// The name that a new file is to get, if `name` is of the form that `libr9` and `acme` give it
/// until it takes another's place: `name.~PID.N`.
pub fn unfinished(name: &str) -> Option<&str> {
    let is_number = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    let (whose, numbers) = name.rsplit_once(".~")?;
    let (pid, count) = numbers.split_once('.')?;
    (!whose.is_empty() && is_number(pid) && is_number(count)).then_some(whose)
}

/// The bytes of a block.
pub const BLOCK: usize = 4096;

/// The bytes that a device writes whole or not at all.
pub const SECTOR: usize = 512;

/// What a block holds.
pub type Block = [u8; BLOCK];

/// Something that keeps blocks, numbered from 0.
pub trait Device {
    /// How many blocks there are.
    fn count(&self) -> u32;

    /// Copy the block `block` to `data`.
    fn read(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str>;

    /// Put `data` in the block `block`, after all that was written before.  A loss of power
    /// may leave any of its sectors as they were, but each whole.
    fn write(&mut self, block: u32, data: &Block) -> Result<(), &'static str>;

    /// Wait until all that was written will outlast a loss of power.
    fn flush(&mut self) -> Result<(), &'static str>;
}

pub const ERR_NOENT: &str = "file does not exist";
pub const ERR_EXISTS: &str = "file already exists";
pub const ERR_NOTDIR: &str = "not a directory";
pub const ERR_ISDIR: &str = "is a directory";
pub const ERR_NOTEMPTY: &str = "directory not empty";
pub const ERR_ROOT: &str = "cannot change the root";
pub const ERR_BADNAME: &str = "bad file name";
pub const ERR_BADMODE: &str = "mode bits not supported";
pub const ERR_FILEMAX: &str = "file too large";
pub const ERR_FULL: &str = "file system full";
pub const ERR_COUNT: &str = "count too small for a directory entry";

/// The error for the name of a user or group that is empty, too long or not plain text.
pub const ERR_BADOWNER: &str = "bad user or group name";

/// The error for a wstat of what the file system itself keeps.
pub const ERR_FIXED: &str = "type, dev, qid and atime cannot change";

/// The error for one more open file than [`NOPEN`].
pub const ERR_TOOMANY: &str = "too many open files";

/// The error for a disk that has no superblock.
pub const ERR_FORMAT: &str = "not a file system";

/// The error for a disk with fewer blocks than the file system on it.
pub const ERR_CUT: &str = "disk smaller than its file system";

/// The error for a disk with fewer blocks than [`BLOCKS_MIN`].
pub const ERR_SMALL: &str = "disk too small";

/// The error for a disk that says what cannot be: [`check`] tells more.
pub const ERR_DAMAGED: &str = "file system damaged";

/// The error for any change after the device has failed to write, or to read what a change that
/// was begun needs.
pub const ERR_STOPPED: &str = "file system stopped by a disk error";

/// The error for any change to a file system that is only read.
pub const ERR_READONLY: &str = "file system is only read";

/// The error for a check with less memory than [`scratch_len`] asks for.
pub const ERR_SCRATCH: &str = "not enough memory to check";
