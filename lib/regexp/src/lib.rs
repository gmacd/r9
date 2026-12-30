//! Plan 9's regular expressions: a pattern is compiled to a program, which is run
//! over a text to find where it matches.
//!
//! # The notation
//!
//! ```text
//! e3:  literal | charclass | '.' | '^' | '$' | '(' e0 ')'
//! e2:  e3 | e2 REP
//! REP: '*' | '+' | '?'
//! e1:  e2 | e1 e2
//! e0:  e1 | e0 '|' e1
//! ```
//!
//! - A literal is any character but `. * + ? [ ] ( ) | \ ^ $`, or any character after
//!   a `\`, except that `\n` is a newline.
//! - A class is `[s]` or `[^s]`, where `s` is not empty and holds characters and
//!   ascending ranges `a-b`.  In `s` a `\` works as outside, `-` and `]` need one,
//!   and so does a `^` that comes first.
//! - `.` is any character but newline, and with [`Options::dot_newline`] newline too.
//!   A negated class never matches newline.
//! - `^` matches at the start of a line: at the start of the text and just after each
//!   newline, but not where [`Regexp::find_at`] begins unless that is one.  `$` matches
//!   at the end of a line: at the end of the text and just before each newline.
//!   Neither takes the newline, so `a$\nb` matches all of `a`, newline, `b`.
//! - With [`Options::one_line`] a newline ends no line, and is a character like any other.
//!
//! A caller whose pattern ends at a delimiter scans from the left, skips the character
//! after each `\`, and stops at the first delimiter it comes to, in a class too.  In
//! `s/a\\/b/` that is the second `/`.  The pattern is what is before it, as it is.  `ed` and `sed`
//! do so, since `regexp(6)` wants a `\` before a delimiter in a class.  Addresses as in `sam` don't
//! end in a class, since `sam(1)` has a question mark written as a member of one.  With the `\`
//! a pattern means the same in all of them.
//!
//! Patterns and texts are bytes that hold UTF-8, and a character is one rune.  A byte
//! that is no part of a rune is a character of its own, above every rune, which only
//! the same byte in a pattern, a range, `.` or a negated class matches.  NUL is a
//! character like any other.
//!
//! # Which match
//!
//! The whole match is the leftmost, and the longest of those that start there.  Of
//! the ways to match that text, the machine keeps the one that at the first
//! difference takes the earlier alternative, or another round of a repetition rather
//! than none.  A way never comes back to the same place in the pattern without taking
//! text, so an empty round of a repetition counts only when it is the one a `+` must
//! have, or that of a `?`.  Each subexpression has the text it matched last on that
//! way, or none:
//!
//! | pattern | text | match | subexpressions |
//! |---|---|---|---|
//! | `b+\|abc?` | `xabcbbb` | `abc` | |
//! | `(a\|ab)(c\|bcd)?` | `abcd` | `abcd` | `a`, `bcd` |
//! | `(a\|ab)(bc\|c)` | `abc` | `abc` | `a`, `bc` |
//! | `(a*)(a*)` | `aa` | `aa` | `aa`, empty |
//! | `((a)\|b)*` | `ab` | `ab` | `b`, `a` |
//! | `(a*\|b)+.*` | `bb` | `bb` | empty |
//! | `(a*\|b)*.*` | `bb` | `bb` | the first `b` |
//!
//! # Folding case
//!
//! With [`Options::fold_case`] a character of the text matches one of the pattern when
//! [`char::to_lowercase`] gives the same for both.  A character whose lower case is
//! more than one is left as it is.  A range matches a character when that, its
//! lower case or its upper case is in it.
//!
//! # Bounds
//!
//! The machine keeps every way to match at once and goes over the text once, never
//! back.  A search takes time in proportion to the length of the text times that of
//! the pattern, and no memory: what it needs is allocated with the program.  That is
//! at most 400 bytes for each instruction, 40 for each byte of the pattern and 16 KiB, and
//! there are at most two instructions for each byte and two more.  [`MAX_PATTERN`],
//! [`MAX_DEPTH`] and [`MAX_INSTRUCTIONS`] are the limits.  A pattern near them is slow,
//! though bounded: a search of 32 KiB can take seconds.
//!
//! What is before a match is passed over much faster than that, a few nanoseconds for a
//! character, when the pattern has at most 256 instructions and case is not folded.
//!
//! [`Regexp::find_within`] ends a search that is more work than its caller wants to wait for.  A
//! character that is passed over so is 1, and one that isn't is at least 8.  Whatever a pattern
//! was, 100 million took at most 0.2 s on a PC.
//!
//! [`Regexp::find_all`] is a search for each match, and each may look at all of the
//! text that is left, so its time can grow as the square of the text's length: with
//! `a*b|a` it does on a run of `a`.
//!
//! # Backward
//!
//! A [`Backward`] searches from a place to the start of the text, as if text and pattern were
//! read from right to left: the match is the one that ends last, and the longest of those that end
//! there.  Subexpressions are those of the way that is preferred when it is read so.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod compile;
mod machine;
mod rune;
mod scout;
mod substitute;

#[cfg(test)]
mod tests;

pub use compile::Builder;
pub use rune::decode;
pub use substitute::substitute;

use alloc::vec::Vec;
use core::cell::RefCell;
use core::fmt;
use core::ops::Range;

use compile::Program;
use machine::Machine;

/// The most bytes in a pattern, or in all those of a [`Builder`].
pub const MAX_PATTERN: usize = 16 * 1024;

/// The most parentheses open at once.
pub const MAX_DEPTH: usize = 250;

/// The most instructions in a program.
pub const MAX_INSTRUCTIONS: usize = 16 * 1024;

/// The most subexpressions a [`Match`] has: those after are matched, not reported.
pub const MAX_GROUPS: usize = 9;

/// How a pattern is to be understood.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// `.` matches newline too.
    pub dot_newline: bool,
    /// Upper and lower case are the same.
    pub fold_case: bool,
    /// The text is one line, whatever it holds: `^` and `$` match only at its ends, and newline is
    /// a character like any other, for `.` and a negated class too.
    pub one_line: bool,
    /// A pattern, an alternative and what is in parentheses may be empty, and match nothing.
    pub may_be_empty: bool,
}

/// A compiled pattern.
pub struct Regexp {
    program: Program,
    machine: RefCell<Machine>,
}

impl Regexp {
    /// Compile `pattern`.
    pub fn new(pattern: impl AsRef<[u8]>) -> Result<Regexp, Error> {
        Regexp::with_options(pattern, Options::default())
    }

    /// Compile `pattern`, understood as `options` say.
    pub fn with_options(pattern: impl AsRef<[u8]>, options: Options) -> Result<Regexp, Error> {
        let mut builder = Builder::new(options);
        builder.add(pattern)?;
        builder.build()
    }

    /// Compile `pattern` with every character in it literal.
    pub fn literal(pattern: impl AsRef<[u8]>) -> Result<Regexp, Error> {
        let mut builder = Builder::new(Options::default());
        builder.add_literal(pattern)?;
        builder.build()
    }

    /// The match in `text`.
    pub fn find(&self, text: &[u8]) -> Option<Match> {
        self.find_at(text, 0)
    }

    /// The match in `text` that starts at the offset `start`, where a character does,
    /// or after it.
    pub fn find_at(&self, text: &[u8], start: usize) -> Option<Match> {
        self.find_within(text, start, &mut { u64::MAX }).unwrap_or(None)
    }

    /// Do as [`find_at`](Regexp::find_at), but fail with [`Error::TooSlow`] when that is more than
    /// `work`, and take from that what was done.
    pub fn find_within(
        &self,
        text: &[u8],
        start: usize,
        work: &mut u64,
    ) -> Result<Option<Match>, Error> {
        self.machine.borrow_mut().search(&self.program, text, start, work)
    }

    /// The first match that is all in `range` of `text`, whose ends are where characters start, by
    /// [`find_within`](Regexp::find_within).  `^` and `$` match only where a line of the whole text
    /// starts and ends.
    pub fn find_in(
        &self,
        text: &[u8],
        range: Range<usize>,
        work: &mut u64,
    ) -> Result<Option<Match>, Error> {
        self.machine.borrow_mut().search_in(&self.program, text, range, work)
    }

    /// Every match in `text`, each looked for from the end of the last.  An empty one
    /// right there is passed over.
    pub fn find_all(&self, text: &[u8]) -> impl Iterator<Item = Match> {
        let mut last_end = None;
        core::iter::from_fn(move || {
            let mut found = self.find_at(text, last_end.unwrap_or(0))?;
            if found.range().is_empty() && last_end == Some(found.end()) {
                let (_, len) = rune::decode(&text[found.end()..])?;
                found = self.find_at(text, found.end() + len)?;
            }
            last_end = Some(found.end());
            Some(found)
        })
    }
}

/// A compiled pattern that is looked for from right to left.
pub struct Backward(Regexp);

impl Backward {
    /// Compile `pattern`.
    pub fn new(pattern: impl AsRef<[u8]>) -> Result<Backward, Error> {
        let mut builder = Builder::backward(Options::default());
        builder.add(pattern)?;
        Ok(Backward(builder.build()?))
    }

    /// The match in `text` that ends last at the offset `end`, where a character starts, or
    /// before it.
    pub fn find_before(&self, text: &[u8], end: usize) -> Option<Match> {
        self.0.find_at(text, end)
    }

    /// Do as [`find_before`](Backward::find_before) within `work`, as [`Regexp::find_within`] does.
    pub fn find_within(
        &self,
        text: &[u8],
        end: usize,
        work: &mut u64,
    ) -> Result<Option<Match>, Error> {
        self.0.find_within(text, end, work)
    }
}

/// Where a pattern matched, in offsets into the text.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Match {
    slots: [usize; SLOTS],
}

/// The start and the end of the match and of each subexpression.
const SLOTS: usize = 2 * (MAX_GROUPS + 1);

/// A slot of a subexpression that has matched nothing.
const UNSET: usize = usize::MAX;

impl Match {
    /// Where the match starts.
    pub fn start(&self) -> usize {
        self.slots[0]
    }

    /// Just past where it ends.
    pub fn end(&self) -> usize {
        self.slots[1]
    }

    /// The whole match.
    pub fn range(&self) -> Range<usize> {
        self.start()..self.end()
    }

    /// What the subexpression matched that has the `n`th left parenthesis, counted
    /// from 1, or with 0 the whole match.  It is `None` when it took no part in the
    /// match, or there is none.
    pub fn group(&self, n: usize) -> Option<Range<usize>> {
        let slots = self.slots.as_chunks::<2>().0.get(n)?;
        (slots[1] != UNSET).then(|| slots[0]..slots[1])
    }
}

impl fmt::Debug for Match {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.debug_list().entries((0..=MAX_GROUPS).map(|n| self.group(n))).finish()
    }
}

/// What is wrong with a pattern or a replacement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    EmptyPattern,
    EmptyAlternative,
    MissingOperand,
    UnmatchedOpen,
    UnmatchedClose,
    UnmatchedOpenBracket,
    UnmatchedCloseBracket,
    EmptyClass,
    MisplacedDash,
    DescendingRange,
    TrailingBackslash,
    PatternTooLong,
    TooDeep,
    ProgramTooLarge,
    NoMemory,
    /// A search was more work than it was given.
    TooSlow,
}

impl Error {
    /// The error in a few words.
    pub const fn as_str(self) -> &'static str {
        match self {
            Error::EmptyPattern => "empty pattern",
            Error::EmptyAlternative => "empty alternative",
            Error::MissingOperand => "missing operand",
            Error::UnmatchedOpen => "unmatched (",
            Error::UnmatchedClose => "unmatched )",
            Error::UnmatchedOpenBracket => "unmatched [",
            Error::UnmatchedCloseBracket => "unmatched ]",
            Error::EmptyClass => "empty class",
            Error::MisplacedDash => "misplaced - in class",
            Error::DescendingRange => "descending range",
            Error::TrailingBackslash => "trailing \\",
            Error::PatternTooLong => "pattern too long",
            Error::TooDeep => "parentheses too deep",
            Error::ProgramTooLarge => "pattern too large",
            Error::NoMemory => "out of memory",
            Error::TooSlow => "search takes too long",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(self.as_str())
    }
}

/// Add `item` to `items`.
fn push<T>(items: &mut Vec<T>, item: T) -> Result<(), Error> {
    items.try_reserve(1).map_err(|_| Error::NoMemory)?;
    items.push(item);
    Ok(())
}
