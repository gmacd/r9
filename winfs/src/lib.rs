//! The window system without its system calls: the windows, the files that programs see
//! them as, and the picture of them all.  The program `wsys` gives it a connection, the
//! memory of the windows and the screen.
//!
//! A window is a small screen.  Its directory has the files `fb` and `fbctl`, which take
//! what the kernel's do, so a program that has the directory before `/dev` draws in the
//! window.  `spike/milestones/M9-windows.md` says what each file does.
//!
//! [`Server`] answers one request at a time.  Two kinds of request may wait, and hold up
//! no other: a read of `frame`, until there is something to show, and a flip, until its
//! picture is on the screen.
//!
//! The other sizes here are bounded, and small beside the pictures.  A program without
//! the memory for them ends, as it does for any allocation.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod area;
mod desk;
mod server;
#[cfg(test)]
mod tests;

pub use area::Rect;
pub use desk::{Surface, WINDOWS_MAX};
pub use server::{MSIZE, Server};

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

/// Where the memory of the pictures comes from.
pub trait Memory {
    type Pictures: Pictures;

    /// New memory of `len` bytes, all zero.
    fn make(&mut self, len: usize) -> Result<Self::Pictures, &'static str>;
}
