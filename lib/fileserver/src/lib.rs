//! The 9P2000 side of a file server, which is the same whatever keeps the files: that is
//! a [`Tree`], or for files that a program makes up a [`Live`], see [`LiveServer`].  The rest here is
//! of the first.  It makes no system call: a program gives [`serve`] a way to read from the
//! connection and one to write to it, and [`Server`] turns one request into its reply.
//!
//! One request is answered at a time, in the order they come, so there is
//! nothing for a Tflush to cancel.  Nobody has to authenticate: the server believes the name
//! in an attach.  What a connection makes or changes is done in the name of the
//! user its attach gave.
//!
//! The server keeps these rules, and the tree need not:
//!
//! - A request is granted only to a user who has the permission, by [`Groups`]: the owner has the
//!   bits of all three sets, a member of the group those of two.
//! - A wstat makes all the changes or none, and a value that is there already is no change.
//!   The length of a file with [`DMAPPEND`](ninep::DMAPPEND) stays as it is.
//! - A new file cannot be read or written by those its directory cannot, and a new
//!   directory has no permission that its directory lacks: see [`new_mode`].
//! - A file with [`DMEXCL`](ninep::DMEXCL) is open by one fid at a time.
//! - One with [`DMAPPEND`](ninep::DMAPPEND) is not emptied by an open with
//!   [`OTRUNC`](ninep::msg::OTRUNC).
//! - A directory is read on from where the last read ended, or from the start.
//! - The time a file was last read is that of the last clunk of a fid that has read it, so
//!   many reads cost one change to the tree.
//!
//! A clock gives the times.  One that stops or goes back gives files such times, and
//! changes nothing else.
//!
//! The server ends only with its connection: when that closes or breaks, or brings a
//! message whose size is under 7 bytes or over the size agreed.  Every fid is clunked
//! then, as if the client had done it.  An error of the tree is the reply to the request
//! that met it, and the next is answered.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod access;
mod live;
mod server;
mod table;
mod tree;
mod users;

pub use access::*;
pub use live::{Live, LiveServer, Outcome, add_stat};
pub use server::*;
pub use table::{ERR_NOMEM, Table, reserve_one, shrink, trim};
pub use tree::{By, ERR_GONE, Id, Tree, new_mode};
pub use users::{ERR_NO_NUMBER, add_user, remove_member};

use ninep::msg::message_len;

/// The error for a connection that cannot be read, or ends inside a message.
pub const ERR_READ: &str = "connection broken";

/// The error for a reply that cannot be written.
pub const ERR_WRITE: &str = "cannot write reply";

/// The error for a message longer than the connection allows.
pub const ERR_TOOBIG: &str = "message too long";

/// The bytes of the size at the front of a message.
const SIZE_LEN: usize = 4;

/// Answer the requests of a connection with `server` until it ends between two messages,
/// and clunk every fid, however it ends.
/// `read` reads up to the length of its buffer and gives how much, zero at the
/// end, or `None` when it fails.  `write` writes all of its buffer or gives
/// false.  Fails when either does, on a message whose size is not one the
/// connection allows, since the next one cannot be found then, and when the tree fails at
/// the last clunks.
pub fn serve<F: Tree, C: FnMut() -> u32>(
    server: &mut Server<F, C>,
    read: impl FnMut(&mut [u8]) -> Option<usize>,
    write: impl FnMut(&[u8]) -> bool,
) -> Result<(), &'static str> {
    serve_holding(server, |_| false, read, write)
}

/// Serve as [`serve`] does, but do and answer nothing of the requests whose messages
/// `is_held` picks.  This is for tests of what a client does meanwhile: a flush of
/// such a request is answered, and the request is over then, as if it had never
/// been sent.
pub fn serve_holding<F: Tree, C: FnMut() -> u32>(
    server: &mut Server<F, C>,
    is_held: impl FnMut(&[u8]) -> bool,
    read: impl FnMut(&mut [u8]) -> Option<usize>,
    write: impl FnMut(&[u8]) -> bool,
) -> Result<(), &'static str> {
    let served = answer_all(server, is_held, read, write);
    let closed = server.clunk_all();
    served.and(closed)
}

fn answer_all<F: Tree, C: FnMut() -> u32>(
    server: &mut Server<F, C>,
    mut is_held: impl FnMut(&[u8]) -> bool,
    mut read: impl FnMut(&mut [u8]) -> Option<usize>,
    mut write: impl FnMut(&[u8]) -> bool,
) -> Result<(), &'static str> {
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
