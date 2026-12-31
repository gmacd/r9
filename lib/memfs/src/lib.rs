//! A 9P2000 file server whose files are in memory: a [`Tree`] for the server of the
//! `fileserver` crate, which answers the requests.  It makes no system call: a
//! program gives [`serve`] a clock, a way to read from the connection and one to write to
//! it.
//!
//! A file belongs to who makes it, and has the group of its directory.  The root belongs to who started
//! the server, and each user is alone in the group of their own name.  A file has the
//! time it was last written and last read, and a directory that of the last file that came,
//! went or was renamed.
//!
//! The server is given a budget, the most bytes its files and fids may take.
//! Each file costs a fixed sum, the length of its name and the memory its bytes
//! are in, until it is removed and no fid has it open, and each fid costs a fixed
//! sum.  A request that would go over is refused with `file system full`.  The
//! budget is not the whole memory of the program: a file that grows may be in two
//! places while it is copied, and what is freed may be too scattered to use again.
//!
//! A request that needs memory when the program has none is refused too, with `out
//! of memory`: no request allocates in a way that cannot fail.  So the server ends
//! only with its connection, or at the start, when there is no memory or budget for the
//! root.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod budget;
mod tree;

#[cfg(test)]
mod testalloc;
#[cfg(test)]
mod tests;

pub use fileserver::{MSIZE, MSIZE_MIN, NFID};
pub use tree::{FILE_MAX, NAME_MAX, Tree};

use fileserver::Server;

/// Serve a new, empty tree of `owner`'s, which may take `budget` bytes, until the connection
/// ends between two messages, as [`fileserver::serve`] does.  `now` gives the seconds since
/// 1970.  Fails at once when the budget has no room for the root.
pub fn serve(
    budget: usize,
    owner: &str,
    now: impl FnMut() -> u32,
    read: impl FnMut(&mut [u8]) -> Option<usize>,
    write: impl FnMut(&[u8]) -> bool,
) -> Result<(), &'static str> {
    let mut server = Server::new(Tree::new(budget, owner)?, now);
    fileserver::serve(&mut server, read, write)
}
