//! A 9P2000 file server whose files are in memory.  It makes no system call: a
//! program gives [`serve`] a way to read from the connection and one to write to
//! it, and [`Server`] turns one request into its reply.
//!
//! One request is answered at a time, in the order they come, so there is
//! nothing for a Tflush to cancel.  There are no users: nobody has to
//! authenticate, every file belongs to [`OWNER`], and the permissions are kept
//! but not enforced.  There is no clock, so a write leaves the times alone: that of
//! the last write is zero until a wstat sets it, and that of the last read always.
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
//! only with its connection: when that closes or breaks, or brings a message
//! whose size is under 7 bytes or over the size agreed.  Its one other end is at
//! the start, when there is no memory or budget for the root.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod server;
mod table;
mod tree;

#[cfg(test)]
mod testalloc;
#[cfg(test)]
mod tests;

pub use server::{MSIZE, MSIZE_MIN, NFID, Server};
pub use tree::{FILE_MAX, NAME_MAX, OWNER};

use ninep::msg::message_len;

/// The error for a connection that cannot be read, or ends inside a message.
pub const ERR_READ: &str = "connection broken";

/// The error for a reply that cannot be written.
pub const ERR_WRITE: &str = "cannot write reply";

/// The error for a message longer than the connection allows.
pub const ERR_TOOBIG: &str = "message too long";

/// The bytes of the size at the front of a message.
const SIZE_LEN: usize = 4;

/// Serve a new, empty tree, which may take `budget` bytes, until the connection
/// ends between two messages.
/// `read` reads up to the length of its buffer and gives how much, zero at the
/// end, or `None` when it fails.  `write` writes all of its buffer or gives
/// false.  Fails when either does, and on a message whose size is not one the
/// connection allows, since the next one cannot be found then, and at once when
/// the budget has no room for the root.
pub fn serve(
    budget: usize,
    read: impl FnMut(&mut [u8]) -> Option<usize>,
    write: impl FnMut(&[u8]) -> bool,
) -> Result<(), &'static str> {
    serve_holding(budget, |_| false, read, write)
}

/// Serve as [`serve`] does, but do and answer nothing of the requests whose messages
/// `is_held` picks.  This is for tests of what a client does meanwhile: a flush of
/// such a request is answered, and the request is over then, as if it had never
/// been sent.
pub fn serve_holding(
    budget: usize,
    mut is_held: impl FnMut(&[u8]) -> bool,
    mut read: impl FnMut(&mut [u8]) -> Option<usize>,
    mut write: impl FnMut(&[u8]) -> bool,
) -> Result<(), &'static str> {
    let mut server = Server::new(budget)?;
    let mut message = [0; MSIZE];
    let mut reply = [0; MSIZE];
    while let Some(len) = read_message(&mut read, &mut message[..server.msize()])? {
        if is_held(&message[..len]) {
            continue;
        }
        let len = server.reply(&message[..len], &mut reply)?;
        if !write(&reply[..len]) {
            return Err(ERR_WRITE);
        }
    }
    Ok(())
}

/// Read one message into the front of `buf`, which has room for the longest,
/// and give its length, or `None` when the connection has ended.
fn read_message(
    read: &mut impl FnMut(&mut [u8]) -> Option<usize>,
    buf: &mut [u8],
) -> Result<Option<usize>, &'static str> {
    if fill(read, &mut buf[..SIZE_LEN])? == 0 {
        return Ok(None);
    }
    let len = message_len(buf)?;
    let rest = buf.get_mut(SIZE_LEN..len).ok_or(ERR_TOOBIG)?;
    if fill(read, rest)? == 0 { Err(ERR_READ) } else { Ok(Some(len)) }
}

/// Fill `buf`, however many reads that takes, and give its length, or zero when
/// the connection ended before the first byte.
fn fill(
    read: &mut impl FnMut(&mut [u8]) -> Option<usize>,
    buf: &mut [u8],
) -> Result<usize, &'static str> {
    let mut got = 0;
    while got < buf.len() {
        match read(&mut buf[got..]) {
            Some(0) if got == 0 => return Ok(0),
            Some(n) if n > 0 => got += n,
            _ => return Err(ERR_READ),
        }
    }
    Ok(got)
}
