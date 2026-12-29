//! An editor like Plan 9's `acme` without its system calls.  So far it has the [`View`] of
//! a text in a rectangle of the screen.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod area;
#[cfg(test)]
#[path = "../../command/src/testalloc.rs"]
mod testalloc;
#[cfg(test)]
mod tests;
mod view;
mod wrap;

pub use area::Rect;
pub use view::{BAR, Bar, Button, Colours, Ink, Spot, Surface, View};
