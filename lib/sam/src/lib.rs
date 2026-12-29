//! The command language of Plan 9's `sam`, for an editor with several texts in windows.
//!
//! [`run`] does the commands of a text, one after another, on the [`Windows`] of the editor.  It
//! knows nothing of screens and files.
//!
//! # Commands
//!
//! Before most commands an [`Address`](edittext::Address) says where they work, their range,
//! which is dot if there is none.
//!
//! | Command | What |
//! |---|---|
//! | `a/text/`, `i/text/`, `c/text/` | put the text after the range, before it, in its place |
//! | `d` | delete the range |
//! | `s/re/text/` | put the text in place of the first match in the range; `s2` the second, `g` after it all |
//! | `m addr`, `t addr` | move or copy the range to after the address |
//! | `p` | print the range |
//! | `=`, `=#` | print which lines or which characters the range is |
//! | `x/re/ cmd` | do the command for each match in the range; without `/re/` for each line |
//! | `y/re/ cmd` | do it for what is before, between and after the matches |
//! | `g/re/ cmd`, `v/re/ cmd` | do it if there is a match in the range, or none |
//! | `{` | do the commands on the next lines, up to a `}`, for the range |
//! | `k` | have the range be the mark, `'` |
//! | an address alone | have it be dot |
//! | `X/re/ cmd`, `Y/re/ cmd` | do the command in each window whose line in the menu has a match, or none |
//! | `b name ...`, `B name ...` | go to the window of the first file; `B` opens all of them |
//! | `n`, `f name` | print the menu; name the file, and print its line |
//! | `D name ...` | close the windows |
//! | `e name`, `r name`, `w name` | read a file in place of the text or the range, write the range |
//! | `u n` | undo the last `n` changes, or do them again if it is less than 0 |
//!
//! `/` may be any other ASCII character that is no letter, digit, blank or `\`.  The last
//! ones may be left out.  In a text `\n` is a newline, `\/` is `/`, and any other `\` is itself;
//! in that of `s` a `\` makes the next character literal, but `\1` is what the first
//! parentheses matched and `&` the whole match.  The text for `a`, `i` and `c` may be on
//! the next lines instead, up to a line with only a `.`.
//!
//! # All at once
//!
//! One command, with all that is in its braces and loops, finds its places in the text as it was,
//! and only then changes it.  Each change must begin where the last one ended, or
//! after it, else it is an error.  The command after it finds the changed text.  All
//! commands of one [`run`] are undone together.
//!
//! After an error all texts, dots and marks are as they were before the first command, but for two
//! things.  What `b B D e u w`, and `f` with a name, did stands, and so do the changes of the
//! commands before them, which are undone apart from those after.  `n`, a plain `f`, and `X` and `Y`
//! without a command only print, and do neither.  And once a command has changed a text, what could be
//! done again there is forgotten.
//!
//! `r` reads a file once for each command, whatever loops it is in, unless that writes in between.
//!
//! # What the manual leaves open
//!
//! - `s` that finds nothing is no error, as one in a loop would undo all others.
//! - `s2/a/b/g` is for the second match and all after it.
//! - `\\` in a text for `a`, `i` and `c` stays two characters, as the manual has a `\` be literal
//!   there; the second one doesn't quote what is after it.
//! - A `\` before a delimiter in an expression makes it literal, whatever it means otherwise.
//! - `^` and `$` in a loop are where a line of the whole text starts and ends, not where the range
//!   does.
//! - The address after `m` and `t` is found from dot, not from the range.
//! - `=` leaves dot where it is.  It prints one line number if the range is in one line, and a newline
//!   at the end of the range is of the line before it.
//! - Dot stays when a loop has no match, and when `g` or `v` doesn't do its command.
//! - A line without anything is passed over, and so is a command with nothing in it: to select
//!   lines there is the mouse.
//! - After `X` and `Y` the window is the one from before.
//! - `b B D e f n u` can't be in `x`, `y` or braces, where what is looked for next might be gone.
//!   `w` can't come after a change in the same command, as the manual doesn't say which text it
//!   writes.
//!
//! What `sam` has and this has not: `"re"` before an address, `cd`, `q`, and `!`, and names
//! that a program prints, as in `B <cmd`.  `|`, `<` and `>` are for the caller, as [`Shell`] says,
//! and only by themselves.
//!
//! # Limits
//!
//! There are at most [`MAX_SOURCE`] bytes, [`MAX_COMMANDS`] commands and [`MAX_DEPTH`] of them in
//! each other, and at most [`MAX_OUTPUT`] bytes are printed.  All searches and loops of one [`run`]
//! together have a limit for their [work](regexp::Regexp::find_within), so that it ends after
//! seconds.  Files count too: there are at most [`MAX_FILES`] reads and writes, and fewer if they
//! are large, but a large one by itself is allowed.  How long these take is not known here, so an
//! editor whose files can be slow has to end that too, by an error from [`Windows`].  What could not be undone isn't done.
//!
//! # Memory
//!
//! No memory is an error like any other.  A change is held twice until it is made: as a [`Batch`],
//! which has 24 bytes for each place, and in the history.

#![no_std]
#![cfg_attr(not(test), forbid(unsafe_code))]

extern crate alloc;

mod engine;
mod parse;

#[cfg(test)]
#[path = "../../command/src/testalloc.rs"]
mod testalloc;
#[cfg(test)]
mod tests;

pub use engine::run;

use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use edittext::{AddressError, Batch, BatchError, NoMemory, Text};

/// The most bytes of commands.
pub const MAX_SOURCE: usize = 64 << 10;

/// The most commands, in all lines.
pub const MAX_COMMANDS: usize = 1000;

/// The most commands that are in each other.
pub const MAX_DEPTH: usize = 50;

/// The most bytes that are printed.
pub const MAX_OUTPUT: usize = 1 << 20;

/// The most times that files are read or written.
pub const MAX_FILES: usize = 500;

/// What is wrong with a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Address(AddressError),
    Expression(regexp::Error),
    /// A change begins before the end of the one before it.
    NotInOrder,
    TooLarge,
    TooMuchOutput,
    TooManyFiles,
    NoMemory,
    TooLong,
    TooManyCommands,
    TooDeep,
    Unknown,
    /// A command that needs another after it has none.
    NoCommand,
    NoDelimiter,
    NoExpression,
    NoAddress,
    /// An address before a command that takes none.
    HasAddress,
    NotEnded,
    BadNumber,
    Unclosed,
    Unopened,
    WindowsInWindows,
    /// A command for files in a loop or in braces.
    NotHere,
    /// It is written after a change in the same command.
    AfterChange,
    NoWindow,
    NotAlone,
    NamesOfProgram,
    Quit,
    ChangeDirectory,
}

impl Error {
    pub const fn as_str(self) -> &'static str {
        match self {
            Error::Address(error) => error.as_str(),
            Error::Expression(error) => error.as_str(),
            Error::NotInOrder => "the changes are not in order",
            Error::TooLarge => "too large to undo",
            Error::TooMuchOutput => "too much to print",
            Error::TooManyFiles => "too much to read and write",
            Error::NoMemory => "out of memory",
            Error::TooLong => "commands too long",
            Error::TooManyCommands => "too many commands",
            Error::TooDeep => "commands nested too deep",
            Error::Unknown => "unknown command",
            Error::NoCommand => "command missing",
            Error::NoDelimiter => "delimiter missing",
            Error::NoExpression => "expression missing",
            Error::NoAddress => "address missing",
            Error::HasAddress => "this command takes no address",
            Error::NotEnded => "newline missing after the command",
            Error::BadNumber => "bad number",
            Error::Unclosed => "} missing",
            Error::Unopened => "} without {",
            Error::WindowsInWindows => "X or Y in another",
            Error::NotHere => "this command can't be in x, y or braces",
            Error::AfterChange => "w after a change needs a line of its own outside of braces",
            Error::NoWindow => "no window",
            Error::NotAlone => "a program can only be run by itself",
            Error::NamesOfProgram => "names can't come from a program",
            Error::Quit => "use Exit",
            Error::ChangeDirectory => "names are relative to the window, and cd isn't needed",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(self.as_str())
    }
}

impl From<AddressError> for Error {
    fn from(error: AddressError) -> Error {
        match error {
            AddressError::Expression(error) => error.into(),
            error => Error::Address(error),
        }
    }
}

impl From<regexp::Error> for Error {
    fn from(error: regexp::Error) -> Error {
        match error {
            regexp::Error::NoMemory => Error::NoMemory,
            error => Error::Expression(error),
        }
    }
}

impl From<BatchError> for Error {
    fn from(error: BatchError) -> Error {
        match error {
            BatchError::NotInOrder => Error::NotInOrder,
            BatchError::NoMemory => Error::NoMemory,
        }
    }
}

impl From<NoMemory> for Error {
    fn from(_: NoMemory) -> Error {
        Error::NoMemory
    }
}

/// An error, and the offset in the commands of the one that it is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failure<E> {
    pub at: usize,
    pub why: E,
}

/// A command about files, which the editor does at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileCommand {
    /// `b`: go to the window of the first of these files that has one.
    Go,
    /// `B`: open these files, and go to the first.
    Open,
    /// `D`: close the windows of these files, or this one.
    Close,
    /// `e`: have the text be that of the file, and the window have its name.
    Load,
    /// `f`: give the window this name.
    Name,
}

/// A program to be run on a range, which only the editor can do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shell<I> {
    pub window: I,
    pub range: Range<usize>,
    /// `|`, `<` or `>`.
    pub first: u8,
    /// Where the rest of its line is in the commands.
    pub line: Range<usize>,
}

/// The windows of an editor, as the commands see them.
pub trait Windows {
    /// What a window is called here.
    type Id: Copy + PartialEq;
    type Error: From<Error>;

    /// Give `each` the windows that have a file's text.
    fn list(&mut self, each: &mut dyn FnMut(Self::Id) -> Result<(), Error>) -> Result<(), Error>;

    /// The text of a window, which is not to be changed.
    fn text(&mut self, id: Self::Id) -> Result<&mut Text, Self::Error>;
    fn dot(&mut self, id: Self::Id) -> Result<Range<usize>, Self::Error>;
    fn mark(&mut self, id: Self::Id) -> Option<Range<usize>>;

    /// Add the name of a window to `out`.
    fn name(&mut self, id: Self::Id, out: &mut Vec<u8>) -> Result<(), Self::Error>;
    fn is_unsaved(&mut self, id: Self::Id) -> bool;

    /// Change the text of a window.  All changes until [`finish`](Windows::finish) are undone
    /// together, and `is_first` says which is the first of them.  It fails only as a whole.
    fn change(&mut self, id: Self::Id, batch: &Batch, is_first: bool) -> Result<(), Self::Error>;
    /// Take the changes back since the first, as if they had never been.
    fn take_back(&mut self, id: Self::Id);
    fn finish(&mut self, id: Self::Id);

    /// Undo the last `n` changes, or do them again if it is less than 0.
    fn undo(&mut self, id: Self::Id, n: isize) -> Result<(), Self::Error>;

    /// Have dot be `range`, and show it if the commands were for this window.
    fn select(
        &mut self,
        id: Self::Id,
        range: Range<usize>,
        is_shown: bool,
    ) -> Result<(), Self::Error>;
    fn set_mark(&mut self, id: Self::Id, range: Range<usize>) -> Result<(), Self::Error>;

    /// The bytes of a file, or of the window's own for an empty name.
    fn read(&mut self, id: Self::Id, name: &[u8]) -> Result<Vec<u8>, Self::Error>;
    /// Write a part of the text to a file, or to the window's own for an empty name.
    fn write(&mut self, id: Self::Id, name: &[u8], range: Range<usize>) -> Result<(), Self::Error>;
    /// Do a command about files, and return the window that the next ones are for.
    fn file(
        &mut self,
        id: Option<Self::Id>,
        command: FileCommand,
        names: &[u8],
    ) -> Result<Option<Self::Id>, Self::Error>;
}
