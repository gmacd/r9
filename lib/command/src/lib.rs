//! What the commands share that needs no system call: flags, paths, dates, times,
//! modes, columns, the expressions of `test`, and the buffers behind input, output and directories.  What does need one is
//! given it as a function, so all of this is tested on the host.  A command
//! uses it through `libr9`.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod columns;
mod date;
mod error;
pub mod expression;
mod flags;
mod input;
mod mode;
pub mod namespace;
mod output;
pub mod path;
mod process;
mod stat;
pub mod time;
mod wait;

#[cfg(test)]
mod testalloc;

pub use columns::columns;
pub use date::Date;
pub use error::{ERR_BOUND, ERR_ELSEWHERE, ERR_NOMEM, ERR_NOTDIR, Error};
pub use flags::Flags;
pub use input::InputBuffer;
pub use mode::Mode;
pub use output::OutputBuffers;
pub use process::Process;
pub use stat::{OwnedStat, Records};
pub use wait::Waited;

use alloc::vec::Vec;

/// The bytes a buffer starts with: the most the kernel moves in one call.
pub const BLOCK_LEN: usize = 8 * 1024;

/// Make `bytes` [`BLOCK_LEN`] long if it is empty, and twice as long if not.
fn grow(bytes: &mut Vec<u8>) -> Result<(), Error> {
    let more = bytes.len().max(BLOCK_LEN);
    bytes.try_reserve_exact(more).map_err(|_| ERR_NOMEM)?;
    bytes.resize(bytes.len() + more, 0);
    Ok(())
}
