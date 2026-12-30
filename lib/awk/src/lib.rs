//! Plan 9's `awk`: a program of patterns and actions is made into instructions, which a machine runs
//! over the records of its input.
//!
//! What it needs of the world is a [`System`], which is the kernel for the command and memory for
//! the tests.
//!
//! # Values
//!
//! - A value is a number, a string, or a string from outside that is also a number if it looks like
//!   one: a decimal number with blanks around it.
//! - A name is a variable, an array or a function throughout a program.  Which one shows in how it is
//!   used, and a program that uses one name in two ways is refused before it starts.
//! - Strings are bytes, and characters are those of UTF-8.  A byte that is part of none is one.
//!
//! # Order
//!
//! - The right side of an assignment is done before the subscripts at its left.
//! - `for (key in array)` goes over the subscripts there are at its start, in the order of their
//!   bytes, but for those that have been deleted when their turn comes.
//! - Output is kept back until there is enough of it, more input is read, a command starts, or a
//!   `close` or `fflush`.
//!
//! # Bounds
//!
//! Statements and expressions can be [`MAX_DEPTH`] deep within each other, and calls of functions
//! [`MAX_CALLS`].  Nothing recurs while a program runs.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod code;
mod parse;
mod record;
mod run;
mod scan;
mod stream;
#[cfg(test)]
mod tests;
mod text;
mod value;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

pub use code::Program;
pub use parse::MAX_DEPTH;
pub use run::{MAX_CALLS, Runner};
pub use scan::{assignment, unescape};

impl Program {
    /// Read the program `text`.  With `is_safe` it can't have commands or name files.
    pub fn parse(text: &[u8], is_safe: bool) -> Result<Program, Error> {
        parse::parse(text, is_safe)
    }
}

/// What is wrong, and the line of the program it is on, if there is one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub line: Option<u32>,
    pub message: String,
}

impl Error {
    pub fn new(message: &str) -> Error {
        Error { line: None, message: message.into() }
    }

    fn at(line: u32, message: &str) -> Error {
        Error { line: Some(line), message: message.into() }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if let Some(line) = self.line {
            write!(f, "{line}: ")?;
        }
        f.write_str(&self.message)
    }
}

/// A function that has to be computed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Function {
    Atan2,
    Cos,
    Exp,
    Log,
    Power,
    Sin,
    Sqrt,
}

/// What a program reads, writes and starts.  Errors are what the system says.
pub trait System {
    type Input;
    type Output;

    fn stdin(&mut self) -> Self::Input;
    fn open(&mut self, name: &[u8]) -> Result<Self::Input, String>;
    fn create(&mut self, name: &[u8], is_append: bool) -> Result<Self::Output, String>;
    /// Start a command whose output is read.
    fn read_from(&mut self, command: &[u8]) -> Result<Self::Input, String>;
    /// Start a command that reads what is written.
    fn write_to(&mut self, command: &[u8]) -> Result<Self::Output, String>;

    /// Add what comes next to `bytes`, and say whether there was more.
    fn read(&mut self, input: &mut Self::Input, bytes: &mut Vec<u8>) -> Result<bool, String>;
    fn write(&mut self, output: &mut Self::Output, bytes: &[u8]) -> Result<(), String>;
    fn write_stdout(&mut self, bytes: &[u8]) -> Result<(), String>;
    fn write_stderr(&mut self, bytes: &[u8]) -> Result<(), String>;

    /// Close it, wait for its command if it has one, and return the [`status`] of that or 0.
    fn close_input(&mut self, input: Self::Input) -> f64;
    fn close_output(&mut self, output: Self::Output) -> f64;

    /// Run a command, and return its [`status`].
    fn run(&mut self, command: &[u8]) -> Result<f64, String>;

    fn warn(&mut self, message: &str);
    /// The seconds since 1970.
    fn time(&mut self) -> f64;
    fn compute(&mut self, function: Function, x: f64, y: f64) -> f64;
}

/// The number for what a command ended with: 0 for an empty message, the number that it is, or 1.
pub fn status(message: &str) -> f64 {
    if message.is_empty() { 0.0 } else { message.parse().map_or(1.0, |n: u32| n.into()) }
}
