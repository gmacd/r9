//! What the small commands on text and files do that needs no system call, so that it is
//! tested on the host.  Each module is for the command of its name, but [`dump`] is for `xd` and
//! [`usage`] for `du`.  Input comes in blocks of any size, and output goes into a buffer or
//! to a function.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

pub mod cal;
pub mod chmod;
pub mod comm;
pub mod dd;
pub mod diff;
pub mod dump;
pub mod file;
pub mod fmt;
pub mod join;
mod runes;
pub mod split;
pub mod strings;
pub mod sum;
pub mod tail;
pub mod tr;
pub mod usage;

#[cfg(test)]
mod tests;

use alloc::vec::Vec;

use command::{ERR_NOMEM, Error};

/// Reads the next line into the buffer, without its newline, and says whether there was one.
pub type NextLine<'a> = dyn FnMut(&mut Vec<u8>) -> bool + 'a;

/// Add `bytes` to `buffer`, or fail when there is no memory.
pub fn append(buffer: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    buffer.try_reserve(bytes.len()).map_err(|_| ERR_NOMEM)?;
    buffer.extend_from_slice(bytes);
    Ok(())
}
