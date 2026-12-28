//! The language of `rc`, Plan 9's shell: everything about it that needs no process.
//!
//! [`parse`] reads a line of commands as a [`List`], and [`print`] writes one as text
//! that reads back as an equal tree.  [`arguments`], [`patterns`] and
//! [`here_document`] say what words come to, and ask a [`World`] for variables, for the
//! output of commands and for the names in directories.
//!
//! # Commands
//!
//! | text | tree |
//! |---|---|
//! | `a; b & c` | a [`List`]: `&` doesn't wait, a newline is as `;` |
//! | `x=1 a b >f` | [`Command::Simple`] |
//! | `a \| b`, `a \|[2] b`, `a \|[3=1] b` | [`Command::Pipeline`] |
//! | `a && b`, `a \|\| b` | [`Command::AndOr`] |
//! | `! a`, `@ a` | [`Command::Not`], [`Command::Subshell`] |
//! | `if(a) b`, `if not b` | [`Command::If`], [`Command::IfNot`] |
//! | `for(x in a b) c`, `while(a) b` | [`Command::For`], [`Command::While`] |
//! | `switch(a){case b; c}` | [`Command::Switch`] |
//! | `~ a b c` | [`Command::Match`] |
//! | `{a; b}` | [`Command::Block`] |
//! | `fn a{b}`, `fn a` | [`Command::Function`], [`Command::RemoveFunction`] |
//!
//! - `|` binds tightest, then `!` and `@`, then `&&` and `||`, which are equal and group
//!   from the left.  The body of `if`, `for` and `while` is all that follows, so
//!   `if(a) b && c` runs `c` only if `a` is true.
//! - A newline may follow `|`, `&&`, `||`, `(`, `{` and the `)` of `if`, `for`, `while`
//!   and `switch`, and `if not`.
//! - Redirections may come before any command, among the arguments of a simple one, and
//!   after the `}` of a block.
//! - Nothing comes between a name, its `=` and the value.  An argument can't have a `=`
//!   outside quotes.
//! - A keyword is one only where a command starts, and not when a `^`, written or free,
//!   follows it: `!$x` is a word.
//! - `case` is one only at the top of a `switch`.  Commands before the first are read
//!   and dropped, as nothing can run them.
//!
//! # Words
//!
//! - Any byte that needs no quotes can be in an unquoted word, `"`, `!` and `~` too.  A
//!   variable's name after `$` goes on through letters, digits, `_`, `*` and all that
//!   isn't ASCII.
//! - Free carets come only after a quoted or an unquoted word: `$x(1).c` and `(a)$x` are
//!   two arguments each.  A written `^` may have blanks around it.
//! - `$$x(1)` is `$` of `$x(1)`, and `$($x)(1)` is the first element of `$$x`.
//! - Only what was written without quotes is a pattern: a `*` out of a variable or a
//!   command stands for itself.
//! - `$0` is empty, as elements count from 1.
//! - Backquotes give the runs of characters that aren't in `$ifs`.  When that is empty
//!   they give one element, the whole output.
//!
//! # Patterns
//!
//! - `*` and `?` match names that start with `.`, other than `.` and `..` themselves.
//! - A class is over at the first `]`: `[]` matches nothing and `[~]` any character.
//!   A `-` that starts or ends a class is itself.  Quoted characters in a class are
//!   themselves.
//! - In a word that is expanded, `/` separates components even in a class, whose `[` is
//!   then not closed.  A word with such a `[` is not expanded.
//!
//! # Limits
//!
//! [`MAX_DEPTH`], [`MAX_WORD`] and [`MAX_COMMAND`]; beyond them is an error.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod eval;
mod parse;
mod pattern;
mod print;
mod rune;
mod scan;
mod tree;
mod value;

#[cfg(test)]
mod tests;

use alloc::{collections::TryReserveError, string::String};
use core::fmt;

pub use eval::{World, arguments, here_document, patterns};
pub use parse::{Parsed, parse};
pub use pattern::{Directories, Pattern, expand, matches_path};
pub use print::{print, print_assignment, print_function};
pub use tree::*;
pub use value::{Text, concatenate, decode, encode, join, select, split};

/// How many commands and words may be inside one another.
pub const MAX_DEPTH: usize = 100;

/// The length of the longest literal word, without its quotes.
pub const MAX_WORD: usize = 64 * 1024;

/// The length of the longest line of commands, with the lines it goes on over and its
/// here documents.
pub const MAX_COMMAND: usize = 1024 * 1024;

/// What is wrong with commands, or what a word can't come to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    line: Option<usize>,
    message: String,
}

impl Error {
    /// An error that is of no line of the input.
    pub fn new(message: impl Into<String>) -> Error {
        Error { line: None, message: message.into() }
    }

    fn on_line(line: usize, message: impl Into<String>) -> Error {
        Error { line: Some(line), message: message.into() }
    }

    /// The line of the input, counted from 1, that can't be read on.
    pub fn line(&self) -> Option<usize> {
        self.line
    }

    /// What is wrong, in a few words.
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if let Some(line) = self.line {
            write!(f, "line {line}: ")?;
        }
        f.write_str(&self.message)
    }
}

impl From<TryReserveError> for Error {
    fn from(_: TryReserveError) -> Error {
        Error::new("out of memory")
    }
}
