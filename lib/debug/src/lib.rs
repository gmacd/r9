//! What a debugger needs to know of a program: the names of its functions and the lines of its
//! calls, which `cargo xtask` puts into the program's file as a table, and where it crashed.
//!
//! [`names_range`] finds the table in the file, [`read_names`] gets it, and [`Names`] reads it.
//! [`names`] says what the table is made of.  [`Code`] looks at the instructions in the file.
//! [`records`] reads the kernel's records of crashes, and [`write_stack`] writes one with the
//! names.  [`Lines`] writes a stack alone, as the kernel does its own.  [`session`] is a debugger.
//! Neither files nor records are trusted: what is wrong with a file is an [`Error`].

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

mod crash;
mod elf;
pub mod exclusive;
pub mod names;
pub mod session;
mod stack;

pub use crash::{Chain, Crash, Identity, records};
pub use elf::{Code, is_call, names_range, read_names};
pub use names::{Function, Line, Names};
pub use stack::{Lines, write_stack};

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
    /// There is no memory for the names.
    NoMemory,
}

impl Error {
    /// The error as a message.
    pub fn as_str(self) -> &'static str {
        match self {
            Error::NotElf => "not a program",
            Error::NoNames => "program has no names",
            Error::BadNames => "names of the program are damaged",
            Error::NoMemory => "no memory",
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
