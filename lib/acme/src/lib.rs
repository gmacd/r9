//! An editor like Plan 9's `acme` without its system calls: what the keys and the mouse do,
//! what is on the screen, and what a program is to do for it.  The program has an [`Editor`] in
//! a [`Session`], which says how to use it, and a [`Server`] of the files by which other programs do.
//!
//! What is here is as Plan 9's manual says, in `acme(1)` and `acme(4)` and where that refers to them `rio(1)`
//! and `sam(1)`, and as in Rob Pike's paper "Acme: A User Interface for Programmers".  Where
//! they leave something open, the module that does it says what was chosen.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod area;
mod body;
mod command;
mod commands;
mod control;
mod desk;
#[cfg(all(test, not(miri)))]
mod disk;
mod dump;
mod edit;
mod editor;
mod events;
mod find;
mod keys;
mod look;
mod message;
mod mouse;
mod names;
mod pane;
#[cfg(test)]
mod played;
mod pointed;
mod report;
#[cfg(all(test, not(miri)))]
mod running;
#[cfg(all(test, not(miri)))]
mod scenes;
mod server;
mod session;
mod strip;
mod tag;
#[cfg(test)]
#[path = "../../command/src/testalloc.rs"]
mod testalloc;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod twins;
mod view;
mod wrap;

pub use area::{Damage, Rect};
pub use commands::Action;
pub use editor::{ColumnId, Editor, Error, Piece, Shared, Side, Task, TextId, Track, WindowId};
pub use message::{Message, Relay, message_len};
pub use mouse::TICK;
pub use report::{OUTPUT_MAX, REPORT_MAX, Report, Request};
pub use server::{MSIZE, Server};
pub use session::{Files, Give, Session};
pub use view::{BAR, Bar, Button, Colours, Ink, Spot, Surface, View};
