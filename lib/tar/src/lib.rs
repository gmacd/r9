//! Archives in the format of `tar`: a header block and the bytes, in whole blocks, for each member,
//! and two empty blocks at the end.
//!
//! [`Reader`] gives the members of an archive, in POSIX's format or an older one, with the names
//! that POSIX and GNU put in members of their own.  [`header`] makes the blocks before the bytes of
//! a member.  [`Options`] is what the first argument of the command asks for.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod header;
mod names;
mod options;
mod reader;
#[cfg(test)]
mod tests;

use alloc::string::String;

pub use header::{Format, Header, end, header};
pub use names::{destination, is_asked_for};
pub use options::{Options, Verb};
pub use reader::{Reader, Source};

/// The bytes of a block.
pub const BLOCK: usize = 512;

/// The bytes that an archive is written by, which its length is a multiple of.
pub const RECORD: usize = 20 * BLOCK;

/// What a member is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    File,
    Directory,
    /// Something that can't be made here, and what it is called.
    Other(&'static str),
}

/// A member of an archive, without its bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub name: String,
    pub kind: Kind,
    /// The nine bits of the permissions.
    pub mode: u32,
    /// The number of bytes that follow, which is 0 for a directory.
    pub size: u64,
    /// The last change, in seconds since 1970.
    pub mtime: u32,
    /// The names of the owner and the group, empty when there are none.
    pub user: String,
    pub group: String,
}

/// The bytes that fill `size` up to whole blocks.
pub fn padding(size: u64) -> usize {
    (size.wrapping_neg() % BLOCK as u64) as usize
}
