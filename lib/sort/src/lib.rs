//! What Plan 9's `sort` and `uniq` do that needs no system call.
//!
//! # The order
//!
//! Lines are compared by their keys, a later one only when all before it are equal, and then by
//! all their bytes.  The key is the whole line when none is given.
//!
//! Text is compared byte by byte.  For UTF-8 that is also the order of the runes.  A byte that
//! is no part of a rune is compared as it is, and counts as one character.  White space is
//! spaces and tabs.
//!
//! | letter | the key |
//! |---|---|
//! | `b` | starts after its white space |
//! | `d` | has only its letters, its digits, of any script, and its white space |
//! | `f` | is in upper case, a Latin letter without its accents |
//! | `i` | has only its characters from space to `~` |
//! | `w` | has no white space |
//! | `n` | is the number it starts with, after white space: a sign, digits, a point and digits, each of which may be missing |
//! | `g` | is such a number with an exponent after it, as in `1.5e-3` |
//! | `M` | is the month whose first three letters it starts with, after white space, in upper or lower case |
//! | `r` | is in the reverse order |
//!
//! Where there is no number it is 0, and where there is no month that is before January.
//! Numbers may have any count of digits, and all of them count.  Of `n`, `g` and `M` the last
//! one given counts, and with one of them `d`, `f`, `i` and `w` do nothing.
//!
//! The letters given as flags are for every key that has none of its own.  A global `r` also
//! reverses the order by all bytes, so that the result is the exact reverse, and the `r` of a key
//! does not.
//!
//! # Keys
//!
//! Fields are strings with a separator between them, or without one strings that are not empty,
//! each with the white space before it.
//!
//! - `+m.n -m.n` is a key from the first position to just before the second: `m` fields and then
//!   `n` characters from the start of the line.
//! - `-k m.n,m.n` counts fields and characters from 1, and the second is the last character of
//!   the key.  There, `.0` or none is the end of the field.
//!
//! Without `.n` the key starts at the start of the field.  Without a second position it ends with
//! the line.  A key that ends after a whole field does not have the separator after it, in
//! either notation.  Characters are counted on past the end of the field, up to that of the
//! line, and a key that would start there or end before its start is empty.
//!
//! Letters follow either position.  A `b` is for that position only, and has the characters
//! counted from after the white space.  The others are for the key.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod character;
mod number;
mod order;
mod parse;
mod text;
pub mod uniq;

#[cfg(test)]
mod tests;

pub use order::Order;
pub use parse::{Command, Fault, parse};
pub use text::Text;
