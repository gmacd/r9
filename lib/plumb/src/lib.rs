//! Messages between programs, as Plan 9's plumb(6) has them: a text, and what is known of it.
//!
//! A packed [`Message`] is six lines and the data.  The lines are who sends it, the port it goes to,
//! the directory it is from, its type, its [`Attributes`], and the number of bytes of the data.  Only
//! the data may have newlines, and nothing follows it.  A program that reads a packed message gives
//! what comes to a [`Reader`], in any pieces.
//!
//! What is more strict than in Plan 9, where such messages are read as something else than was
//! meant:
//!
//! - The number has only digits, and no zero before others.
//! - More bytes than the number says are an error.
//! - An attribute that can't be read, or has the name of an earlier one, is an error.
//! - No part has a zero byte.
//!
//! What a program of Plan 9 packs is read all the same, but for these last two.
//!
//! [`Rules`] say what is done with a message.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod attributes;
mod message;
mod rules;
#[cfg(test)]
#[path = "../../command/src/testalloc.rs"]
mod testalloc;
#[cfg(test)]
mod tests;

pub use attributes::Attributes;
pub use message::{MESSAGE_MAX, Message, Reader};
pub use rules::*;

use alloc::vec::Vec;

pub const ERR_NOMEM: &str = "out of memory";
pub const ERR_LONG: &str = "message too long";
pub const ERR_MORE: &str = "more bytes than the message says";
pub const ERR_NUMBER: &str = "bad number of bytes in message";
pub const ERR_ZERO: &str = "zero byte in message";
pub const ERR_NEWLINE: &str = "newline outside the data of message";
pub const ERR_ATTRIBUTE: &str = "bad attribute in message";
pub const ERR_TWICE: &str = "attribute twice in message";
pub const ERR_UNFINISHED: &str = "message ends too early";

/// Add `bytes` to `to`.
fn add(to: &mut Vec<u8>, bytes: &[u8]) -> Result<(), &'static str> {
    to.try_reserve(bytes.len()).map_err(|_| ERR_NOMEM)?;
    to.extend_from_slice(bytes);
    Ok(())
}

fn push<T>(to: &mut Vec<T>, item: T) -> Result<(), &'static str> {
    to.try_reserve(1).map_err(|_| ERR_NOMEM)?;
    to.push(item);
    Ok(())
}

fn copy(bytes: &[u8]) -> Result<Vec<u8>, &'static str> {
    let mut to = Vec::new();
    to.try_reserve_exact(bytes.len()).map_err(|_| ERR_NOMEM)?;
    to.extend_from_slice(bytes);
    Ok(to)
}
