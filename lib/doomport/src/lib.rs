//! What the port of Doom works out itself, apart from r9 and from the game: where the picture
//! goes on a screen, which files its options name, which of the game's keys a keyboard's messages mean, and how its sounds are
//! mixed.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod args;
pub mod keys;
pub mod scale;
pub mod sound;

/// The size of the game's picture.
pub const WIDTH: usize = 320;
pub const HEIGHT: usize = 200;
