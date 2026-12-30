//! What a debugger needs to know of a program: the names of its functions, which `cargo xtask`
//! puts into the program's file as a table.
//!
//! [`names_range`] finds the table in the file, and [`Names`] reads it.  [`names`] says what the
//! table is made of.  The file isn't trusted: what is wrong with it is an [`Error`].

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

mod elf;
pub mod names;

pub use elf::names_range;
pub use names::{Function, Names};

use core::fmt;

/// Why there are no names to be had from a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The file isn't a 64-bit little-endian ELF file, or its headers are damaged.
    NotElf,
    /// The program has no table of names.
    NoNames,
    /// The table is damaged, cut short, or of another version of the format.
    BadNames,
}

impl Error {
    /// The error as a message.
    pub fn as_str(self) -> &'static str {
        match self {
            Error::NotElf => "not a program",
            Error::NoNames => "program has no names",
            Error::BadNames => "names of the program are damaged",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl core::error::Error for Error {}

/// The `N` bytes of `bytes` from `at` on, if it has them.
fn array<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    bytes.get(at..)?.first_chunk().copied()
}

/// The little-endian number at `at` in `bytes`.
fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    array(bytes, at).map(u32::from_le_bytes)
}
