//! Plan 9's `sed`: a script of commands, run over each line of an input.
//!
//! A cycle copies the next line, without its newline, to the pattern space, does each
//! command whose addresses select the line, and writes the pattern space and a newline,
//! also when the last line of the input had none.  With [`Options::quiet`] it writes
//! only what the commands do.
//!
//! # Scripts
//!
//! A command is `[address [, address]] [!] function [argument]`.  It ends at the end of
//! the line, at a `;`, or before a `}` or a `#`, which begins a comment.  There may be
//! blanks before it, around its addresses and at its end.
//!
//! - An address is a line's number, counted from 1, `$` for the last line, or `/re/`
//!   for a line whose pattern space an expression matches.  `\cREc` is the same with
//!   any character for `c`.
//! - One address selects each line it is true of.  Two select from a line the first is
//!   true of through the next the second is, or through the end of the input, and then
//!   look for the first again.  The second is not tried on the line the range starts
//!   at, but when it is a number not beyond that line, the range is that one line.
//! - `!` selects the other lines.
//!
//! | function | what it does |
//! |---|---|
//! | `a\` text | writes the text at the end of the cycle, or before `n` reads a line |
//! | `c\` text | deletes the pattern space, writes the text, at the end of the range when there are two addresses, and starts the next cycle |
//! | `d` | deletes the pattern space and starts the next cycle |
//! | `i\` text | writes the text |
//! | `n` | writes the pattern space, unless quiet, and replaces it with the next line; when there is none it is `q` |
//! | `p` | writes the pattern space |
//! | `q` | goes to the end of the cycle, and there is no other |
//! | `s/re/replacement/` | replaces the first match as [`regexp::substitute`] does; then `g` replaces all, and `p` writes the pattern space if there was one |
//! | `y/abc/xyz/` | replaces each character of the first list with the one at its place in the second |
//! | `=` | writes the line's number |
//! | `{` commands `}` | does the commands |
//!
//! A text is the lines after the function's, each but the last ending in `\`.  Blanks
//! that start a line are dropped, and a `\` keeps the character after it as it is, a
//! blank too.
//!
//! Expressions are those of [`regexp`], and an empty one is the one before it in the
//! script.  `s` and `y` take any character but `\` and newline in place of `/`, and a
//! `\` before that makes it an ordinary character.  A newline in a replacement has a `\`
//! before it.  In the lists of `y`, `\n` is a newline, and `\` before any other
//! character is that character.
//!
//! The functions `b D g G h H N P r t w x :` and the flag `w` of `s` are refused.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod parse;
mod rune;

#[cfg(test)]
mod tests;

use alloc::{rc::Rc, string::String, vec, vec::Vec};
use core::fmt;

use regexp::{Regexp, substitute};

/// The input, a line at a time.
pub trait Lines {
    /// The next line without its newline, or `None` at the end.
    fn next_line(&mut self) -> Result<Option<&[u8]>, Error>;

    /// Whether there is no line after the last one given.  This is asked only when the
    /// script needs to know, as an answer may have to wait for more input.
    fn is_last(&mut self) -> Result<bool, Error>;
}

/// Where the output goes.
pub trait Sink {
    /// Add `bytes` to the output.
    fn write(&mut self, bytes: &[u8]);
}

/// What is wrong with a script, or what ended a run.
#[derive(Debug)]
pub struct Error {
    line: Option<usize>,
    message: String,
}

impl Error {
    /// An error that is of no line of the script.
    pub fn new(message: impl Into<String>) -> Error {
        Error { line: None, message: message.into() }
    }

    /// The line of the script, counted from 1, that the wrong command starts on.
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

impl From<regexp::Error> for Error {
    fn from(err: regexp::Error) -> Error {
        Error::new(err.as_str())
    }
}

/// How a script is run.
#[derive(Clone, Copy, Default)]
pub struct Options {
    /// Write only what the commands do.
    pub quiet: bool,
    /// Every `s` has the flag `g`.
    pub global: bool,
}

/// A script, ready to run.
pub struct Script {
    commands: Vec<Command>,
    is_quiet: bool,
}

struct Command {
    addresses: Addresses,
    is_negated: bool,
    function: Function,
}

enum Addresses {
    All,
    One(Address),
    Range(Address, Address),
}

enum Address {
    Number(usize),
    Last,
    Match(Rc<Regexp>),
}

/// Texts have the newline of their last line.
enum Function {
    Append(Vec<u8>),
    Change(Vec<u8>),
    Delete,
    Insert(Vec<u8>),
    Next,
    Number,
    Print,
    Quit,
    Substitute(Substitution),
    /// Characters, as [`rune::decode`] numbers them, and what replaces each.
    Transliterate(Vec<(u32, u32)>),
    /// The commands after this one, up to the index it holds.
    Block(usize),
}

struct Substitution {
    regexp: Rc<Regexp>,
    replacement: Vec<u8>,
    is_global: bool,
    is_printed: bool,
}

impl Script {
    /// Read a whole script.
    pub fn parse(text: &[u8], options: Options) -> Result<Script, Error> {
        let commands = parse::commands(text, options.global)?;
        Ok(Script { commands, is_quiet: options.quiet })
    }

    /// Run the script over the lines of `input`.
    pub fn run(&self, input: &mut dyn Lines, output: &mut dyn Sink) -> Result<(), Error> {
        let runner = Runner {
            script: self,
            input,
            output,
            in_range: vec![false; self.commands.len()],
            number: 0,
            pattern: Vec::new(),
            spare: Vec::new(),
            appended: Vec::new(),
        };
        runner.run()
    }
}

/// The state of a run.
struct Runner<'a> {
    script: &'a Script,
    input: &'a mut dyn Lines,
    output: &'a mut dyn Sink,
    /// For each command, whether the next line is in the range its addresses began.
    in_range: Vec<bool>,
    /// The number of the last line read.
    number: usize,
    /// The pattern space.
    pattern: Vec<u8>,
    /// Where the next pattern space is made.
    spare: Vec<u8>,
    /// The texts to write before the next line is read.
    appended: Vec<&'a [u8]>,
}

/// How the commands of a cycle ended.
enum End {
    /// The pattern space is to be written.
    Reached,
    /// The pattern space is deleted.
    Deleted,
    /// The pattern space is to be written, and this is the last cycle.
    Quit,
}

impl Runner<'_> {
    fn run(mut self) -> Result<(), Error> {
        while self.read_line()? {
            let end = self.run_commands()?;
            if !matches!(end, End::Deleted) {
                self.write_unless_quiet();
            }
            self.write_appended();
            if matches!(end, End::Quit) {
                break;
            }
        }
        Ok(())
    }

    fn run_commands(&mut self) -> Result<End, Error> {
        let script = self.script;
        let mut at = 0;
        while let Some(command) = script.commands.get(at) {
            let is_selected = self.selects(at, command)?;
            let is_in_range = self.in_range[at];
            at += 1;
            if !is_selected {
                if let Function::Block(end) = command.function {
                    at = end;
                }
                continue;
            }
            match &command.function {
                Function::Block(_) => {}
                Function::Append(text) => self.appended.push(text),
                Function::Change(text) => {
                    if !is_in_range || self.input.is_last()? {
                        self.output.write(text);
                    }
                    return Ok(End::Deleted);
                }
                Function::Delete => return Ok(End::Deleted),
                Function::Insert(text) => self.output.write(text),
                Function::Next => {
                    if self.input.is_last()? {
                        return Ok(End::Quit);
                    }
                    self.write_unless_quiet();
                    self.write_appended();
                    self.read_line()?;
                }
                Function::Number => self.write_number(),
                Function::Print => self.write_pattern(),
                Function::Quit => return Ok(End::Quit),
                Function::Substitute(substitution) => self.substitute(substitution)?,
                Function::Transliterate(pairs) => self.transliterate(pairs)?,
            }
        }
        Ok(End::Reached)
    }

    /// Whether the command at the index `at` is to be done.
    fn selects(&mut self, at: usize, command: &Command) -> Result<bool, Error> {
        let is_addressed = match &command.addresses {
            Addresses::All => true,
            Addresses::One(address) => self.matches(address)?,
            Addresses::Range(first, second) => self.is_in_range(at, first, second)?,
        };
        Ok(is_addressed != command.is_negated)
    }

    /// Whether the line is in a range of the command at the index `at`.  A range that
    /// ends at a number is also over when `n` has read past that line.
    fn is_in_range(&mut self, at: usize, first: &Address, second: &Address) -> Result<bool, Error> {
        let is_past = matches!(second, Address::Number(number) if *number < self.number);
        if self.in_range[at] && !is_past {
            self.in_range[at] = !self.matches(second)?;
            return Ok(true);
        }
        let is_first = self.matches(first)?;
        let is_only = matches!(second, Address::Number(number) if *number <= self.number);
        self.in_range[at] = is_first && !is_only;
        Ok(is_first)
    }

    fn matches(&mut self, address: &Address) -> Result<bool, Error> {
        match address {
            Address::Number(number) => Ok(*number == self.number),
            Address::Last => self.input.is_last(),
            Address::Match(regexp) => Ok(regexp.find(&self.pattern).is_some()),
        }
    }

    /// Read the next line to the pattern space, or say that there is none.
    fn read_line(&mut self) -> Result<bool, Error> {
        let Some(line) = self.input.next_line()? else { return Ok(false) };
        self.number += 1;
        self.pattern.clear();
        extend(&mut self.pattern, line)?;
        Ok(true)
    }

    fn substitute(&mut self, substitution: &Substitution) -> Result<(), Error> {
        let Substitution { regexp, replacement, is_global, is_printed } = substitution;
        let limit = if *is_global { usize::MAX } else { 1 };
        let mut copied = None;
        self.spare.clear();
        for found in regexp.find_all(&self.pattern).take(limit) {
            extend(&mut self.spare, &self.pattern[copied.unwrap_or(0)..found.start()])?;
            substitute(replacement, &found, &self.pattern, &mut self.spare)?;
            copied = Some(found.end());
        }
        let Some(copied) = copied else { return Ok(()) };
        extend(&mut self.spare, &self.pattern[copied..])?;
        core::mem::swap(&mut self.pattern, &mut self.spare);
        if *is_printed {
            self.write_pattern();
        }
        Ok(())
    }

    fn transliterate(&mut self, pairs: &[(u32, u32)]) -> Result<(), Error> {
        self.spare.clear();
        for character in rune::characters(&self.pattern) {
            let pair = pairs.iter().find(|pair| pair.0 == character);
            let mut buffer = [0; 4];
            let bytes = rune::encode(pair.map_or(character, |pair| pair.1), &mut buffer);
            extend(&mut self.spare, bytes)?;
        }
        core::mem::swap(&mut self.pattern, &mut self.spare);
        Ok(())
    }

    fn write_unless_quiet(&mut self) {
        if !self.script.is_quiet {
            self.write_pattern();
        }
    }

    fn write_pattern(&mut self) {
        self.output.write(&self.pattern);
        self.output.write(b"\n");
    }

    fn write_appended(&mut self) {
        for text in self.appended.drain(..) {
            self.output.write(text);
        }
    }

    fn write_number(&mut self) {
        let _ = fmt::Write::write_fmt(&mut Text(self.output), format_args!("{}\n", self.number));
    }
}

/// A [`Sink`] as the formatter sees it.
struct Text<'a>(&'a mut dyn Sink);

impl fmt::Write for Text<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.write(text.as_bytes());
        Ok(())
    }
}

fn extend(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    out.try_reserve(bytes.len()).map_err(|_| regexp::Error::NoMemory)?;
    out.extend_from_slice(bytes);
    Ok(())
}
