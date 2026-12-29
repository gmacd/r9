//! What the port of Doom works out itself, apart from r9 and from the game: where the picture
//! goes on a screen, and which of the game's keys a keyboard's messages mean.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod keys;
pub mod scale;

/// The size of the game's picture.
pub const WIDTH: usize = 320;
pub const HEIGHT: usize = 200;
