//! The window system without its system calls: the windows, the files that programs see
//! them as, and the picture of them all.  The program `wsys` gives it a connection, the
//! memory of the windows and the screen.
//!
//! A window is a small screen.  Its directory has the files `fb` and `fbctl`, which take
//! what the kernel's do, so a program that has the directory before `/dev` draws in the
//! window.  `spike/milestones/M9-windows.md` says what each file does.  Its `mouse` and
//! `kbd` are as the kernel's, which `port/src/devinput.rs` describes, but that the position
//! is counted from the corner of the window's picture, and that one read of each can wait.
//! Its `cons` and `consctl` are as the kernel's, which `port/src/cons.rs` describes, but that
//! `notegroup` needs a pid, and what is written to `cons` is the text of the window, which
//! `lib/wintext` describes.  `saves` and a pid, written to `consctl`, says that this program has
//! something to save when the machine is halted, for as long as that file is open.  The text is to
//! be seen until a program that has `fb` open to write has drawn something, and again once that is
//! closed.  The next one starts with a black picture.  The text gets the characters that are typed
//! while none has `kbd` open.  `text` has all of it, and `snarf`, which is the same file in all
//! windows, what was cut or copied.  `m x y` written to
//! `mouse` puts the mouse at a place in the window, and is only for the current one.
//!
//! [`Server`] answers one request at a time, and waits for nothing else.  Other processes
//! wait for the display and for input, and tell it in requests, by the files of the tree
//! `private`, which can be attached once.  Some kinds of request may wait for those, and
//! hold up no other: a read of `frame`, until there is something to show, a flip, until its
//! picture is on the screen, a read of `mouse`, `kbd`, `cons`, `sweep`, `pick`, `drag`,
//! `notes` or `start`, and a write to `cons` when the window got much text since the last frame.
//!
//! A window can be a popup, which has the mouse for as long as it is there.  `hand` says
//! what that is, and when a script is started that may make one.  What a script does with it
//! is not known here.
//!
//! A frame is composed when one is asked for and something has changed.  What changes
//! before that is in the same frame, so a mouse that moves faster than the display is drawn
//! once, where it is then.
//!
//! The other sizes here are bounded, and small beside the pictures.  A program without
//! the memory for them ends, as it does for any allocation.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod area;
mod consoles;
mod copies;
mod cursor;
mod desk;
mod edges;
mod hand;
mod inputs;
mod overlay;
mod select;
mod server;
#[cfg(test)]
mod tests;

use alloc::vec;
use alloc::vec::Vec;

use ninep::msg::message_len;

pub use area::Rect;
pub use desk::{Surface, WINDOWS_MAX};
pub use server::{MSIZE, Server, connection, has_open};

const ERR_READ: &str = "connection broken";
const ERR_WRITE: &str = "cannot write reply";
const ERR_TOOBIG: &str = "message too long";

/// The bytes of the size at the front of a message.
const SIZE_LEN: usize = 4;

/// The bytes of a pixel: blue, green, red, and one that is all ones.
pub const PIXEL_LEN: usize = 4;

/// The two pictures of a window, in memory that a program may be drawing in: what is
/// read while it draws can be any mix of old and new.
pub trait Pictures {
    /// The path that a program attaches the memory by.
    fn path(&self) -> &str;

    /// Take the path away.  What has the memory attached keeps it.
    fn unname(&mut self);

    /// Copy pixels from the byte `at` on, a whole number of pixels from the start.
    fn pixels(&self, at: usize, to: &mut [u32]);

    fn read(&self, at: usize, to: &mut [u8]);

    fn write(&mut self, at: usize, from: &[u8]);
}

/// Serve `server` until its connection ends between two messages, or its last frame has
/// been taken, and draw the frames on `surface`.  `read` reads up to the length of its
/// buffer and gives how much, zero at the end, or `None` when it fails.  `write` writes
/// all of its buffer or gives false.  `clock` gives the time in milliseconds, and `move_mouse` puts
/// the machine's mouse at a place on the screen.  Neither waits for anything.  Fails when a read or a write does, and on a message whose size is not one the
/// connection allows.
pub fn serve<M: Memory>(
    mut server: Server<M>,
    surface: &mut impl Surface,
    mut read: impl FnMut(&mut [u8]) -> Option<usize>,
    mut write: impl FnMut(&[u8]) -> bool,
    mut clock: impl FnMut() -> u32,
    mut move_mouse: impl FnMut(i32, i32),
) -> Result<(), &'static str> {
    let mut message = vec![0; MSIZE];
    let mut replies = Vec::new();
    while !server.is_over() {
        if !fill(&mut read, &mut message[..SIZE_LEN])? {
            return Ok(());
        }
        let len = message_len(&message)?;
        let rest = message[..server.msize()].get_mut(SIZE_LEN..len).ok_or(ERR_TOOBIG)?;
        if !fill(&mut read, rest)? {
            return Err(ERR_READ);
        }
        replies.clear();
        server.set_time(clock());
        server.request(&message[..len], &mut replies)?;
        if let Some((x, y)) = server.take_mouse_place() {
            move_mouse(x, y);
        }
        if server.is_due() {
            server.compose(surface, &mut replies);
        }
        if !replies.is_empty() && !write(&replies) {
            return Err(ERR_WRITE);
        }
    }
    Ok(())
}

/// Fill `buf`, however many reads that takes.  Return false when the connection ended
/// before the first byte.
fn fill(
    read: &mut impl FnMut(&mut [u8]) -> Option<usize>,
    buf: &mut [u8],
) -> Result<bool, &'static str> {
    let mut got = 0;
    while got < buf.len() {
        match read(&mut buf[got..]) {
            Some(0) if got == 0 => return Ok(false),
            Some(n) if n > 0 => got += n,
            _ => return Err(ERR_READ),
        }
    }
    Ok(true)
}

/// Where the memory of the pictures comes from.
pub trait Memory {
    type Pictures: Pictures;

    /// New memory of `len` bytes, all zero.
    fn make(&mut self, len: usize) -> Result<Self::Pictures, &'static str>;
}
