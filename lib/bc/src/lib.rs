//! The language of `bc`, for numbers of any length.  A [`Calculator`] reads a program line by line
//! through its [`World`], runs each statement as soon as it is whole, and gives what is printed to
//! the world too.
//!
//! A statement is made into a list of steps for a machine with a stack, so that neither a long
//! expression nor a deep recursion of functions takes any of the program's own stack.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;
#[cfg(test)]
extern crate std;

mod number;
mod parse;
mod run;
mod scan;
#[cfg(test)]
mod tests;

pub use number::{DIGITS_MAX, Number};
pub use run::{CALLS_MAX, Calculator, SCALE_MAX, World};

/// What is wrong with a program, or in a calculation.
pub type Error = &'static str;

/// The error of what an interrupt ended.
pub const ERR_INTERRUPTED: Error = "interrupted";

/// The mathematical library, which is a program itself.
pub const LIBRARY: &str = include_str!("library.bc");

/// How many digits after the point there are with the library.
pub const LIBRARY_SCALE: u32 = 50;
