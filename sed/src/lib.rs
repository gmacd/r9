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
//! - A range that `n` or `N` reads past the end of is over.  The text of its `c` is then
//!   written when the `c` is next come to, or at the end of the input.
//!
//! | function | what it does |
//! |---|---|
//! | `a\` text | writes the text at the end of the cycle, or before `n` or `N` reads a line |
//! | `c\` text | deletes the pattern space, writes the text, at the end of the range when there are two addresses, and starts the next cycle |
//! | `d` | deletes the pattern space and starts the next cycle |
//! | `D` | deletes the pattern space through its first newline and starts the next cycle on what is left, without reading a line; when there is no newline it is `d` |
//! | `g`, `G` | replaces the pattern space with the hold space, or adds a newline and the hold space to it |
//! | `h`, `H` | replaces the hold space with the pattern space, or adds a newline and the pattern space to it |
//! | `i\` text | writes the text |
//! | `n` | writes the pattern space, unless quiet, and replaces it with the next line; when there is none it is `q` |
//! | `N` | adds a newline and the next line to the pattern space; when there is none it is `q` |
//! | `p` | writes the pattern space |
//! | `P` | writes the pattern space through its first newline, or all of it and a newline when there is none |
//! | `q` | goes to the end of the cycle, and there is no other |
//! | `r` file | writes what is in the file when an `a` text would be written, in order with those; one that cannot be read is passed over |
//! | `s/re/replacement/` | replaces the first match as [`regexp::substitute`] does; then `g` replaces all, `p` writes the pattern space if there was one, and `w` file, which is the last, adds it to the file |
//! | `w` file | adds the pattern space and a newline to the file |
//! | `x` | exchanges the pattern space and the hold space |
//! | `y/abc/xyz/` | replaces each character of the first list with the one at its place in the second |
//! | `=` | writes the line's number |
//! | `{` commands `}` | does the commands |
//! | `:` label | marks a place, and takes no address |
//! | `b` label | goes on from the label, or from the end of the script when it is empty |
//! | `t` label | is `b` if an `s` has replaced anything since a cycle last read its line or a `t` went to its label |
//!
//! The hold space starts empty and is kept from cycle to cycle.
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
//! A label, after `:` as after `b` and `t`, ends before a `;` or a `}` or at the end of
//! the line, and may hold anything else, a `#` too.  Blanks around it do not count.  It
//! has at most 64 bytes.
//!
//! The name of a file is the rest of the line after exactly one blank.  The files that
//! a script writes, at most 120, are all emptied, or created, before a line is read.
//! What `r` reads is written as it is, without a newline when the file ends in none.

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

/// The files that a script names.
pub trait Files {
    /// Create the file `name`, or empty it.  This is asked once for each file that the
    /// script writes, before the first line is read.
    fn create(&mut self, name: &str) -> Result<(), Error>;

    /// Add `bytes` to the file that was the `file`th created, counted from 0.
    fn append(&mut self, file: usize, bytes: &[u8]) -> Result<(), Error>;

    /// Write what is in the file `name` to `output`, or nothing if it cannot be read.
    fn read(&mut self, name: &str, output: &mut dyn Sink);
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
    /// The names of the files to write.
    files: Vec<String>,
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

/// Texts have the newline of their last line.  Files to write are indices of
/// [`Script::files`], and places to go to are indices of [`Script::commands`].
enum Function {
    Append(Vec<u8>),
    Branch(usize),
    BranchIfSubstituted(usize),
    Change(Vec<u8>),
    Delete,
    DeleteLine,
    Exchange,
    GetHold,
    GetHoldAfter,
    Hold,
    HoldAfter,
    Insert(Vec<u8>),
    Next,
    NextAfter,
    Number,
    Print,
    PrintLine,
    Quit,
    ReadFile(String),
    Substitute(Substitution),
    /// Characters, as [`rune::decode`] numbers them, and what replaces each.
    Transliterate(Vec<(u32, u32)>),
    WriteFile(usize),
    /// The commands after this one, up to the place it holds.
    Block(usize),
}

struct Substitution {
    regexp: Rc<Regexp>,
    replacement: Vec<u8>,
    is_global: bool,
    is_printed: bool,
    file: Option<usize>,
}

impl Script {
    /// Read a whole script.
    pub fn parse(text: &[u8], options: Options) -> Result<Script, Error> {
        parse::script(text, options)
    }

    /// Run the script over the lines of `input`.  A script can loop for ever.
    pub fn run(
        &self,
        input: &mut dyn Lines,
        output: &mut dyn Sink,
        files: &mut dyn Files,
    ) -> Result<(), Error> {
        self.run_within(None, input, output, files)
    }

    /// Run the script, or give up once its commands have gone over `work` bytes, if that
    /// is some, where each command counts as one more.
    fn run_within(
        &self,
        work: Option<usize>,
        input: &mut dyn Lines,
        output: &mut dyn Sink,
        files: &mut dyn Files,
    ) -> Result<(), Error> {
        let runner = Runner {
            script: self,
            input,
            output,
            files,
            work,
            in_range: vec![false; self.commands.len()],
            number: 0,
            is_substituted: false,
            pattern: Vec::new(),
            hold: Vec::new(),
            spare: Vec::new(),
            appended: Vec::new(),
        };
        runner.run()
    }
}

const TOO_MUCH_WORK: &str = "too much work";

/// The state of a run.
struct Runner<'a> {
    script: &'a Script,
    input: &'a mut dyn Lines,
    output: &'a mut dyn Sink,
    files: &'a mut dyn Files,
    /// What is left of the work the run may do, if there is a limit.
    work: Option<usize>,
    /// For each command, whether the next line is in the range its addresses began.
    in_range: Vec<bool>,
    /// The number of the last line read.
    number: usize,
    /// The flag of `t`.
    is_substituted: bool,
    /// The pattern space.
    pattern: Vec<u8>,
    /// The hold space.
    hold: Vec<u8>,
    /// Where the next pattern space is made.
    spare: Vec<u8>,
    /// What to write before the next line is read.
    appended: Vec<Appended<'a>>,
}

/// What `a` or `r` adds to the output.
enum Appended<'a> {
    Text(&'a [u8]),
    /// What is in the file of this name.
    File(&'a str),
}

/// How the commands of a cycle ended.
enum End {
    /// The pattern space is to be written.
    Reached,
    /// The pattern space is deleted.
    Deleted,
    /// The next cycle is to start on the pattern space as it is.
    Restarted,
    /// The pattern space is to be written, and this is the last cycle.
    Quit,
}

impl<'a> Runner<'a> {
    fn run(mut self) -> Result<(), Error> {
        for name in &self.script.files {
            self.files.create(name)?;
        }
        let mut has_line = self.start_cycle()?;
        while has_line {
            let end = self.run_commands()?;
            if !matches!(end, End::Restarted) {
                self.end_changes()?;
            }
            if let End::Reached | End::Quit = end {
                self.write_unless_quiet();
            }
            self.write_appended();
            has_line = match end {
                End::Reached | End::Deleted => self.start_cycle()?,
                End::Restarted => true,
                End::Quit => false,
            };
        }
        Ok(())
    }

    /// Read a line to start a cycle on, or say that there is none.
    fn start_cycle(&mut self) -> Result<bool, Error> {
        self.is_substituted = false;
        self.pattern.clear();
        self.read_line()
    }

    fn run_commands(&mut self) -> Result<End, Error> {
        let script = self.script;
        let mut at = 0;
        while let Some(command) = script.commands.get(at) {
            self.count_work()?;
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
                Function::Append(text) => self.append(Appended::Text(text))?,
                Function::Branch(to) => at = *to,
                Function::BranchIfSubstituted(to) => {
                    if core::mem::take(&mut self.is_substituted) {
                        at = *to;
                    }
                }
                Function::Change(text) => {
                    if !is_in_range {
                        self.output.write(text);
                    }
                    return Ok(End::Deleted);
                }
                Function::Delete => return Ok(End::Deleted),
                Function::DeleteLine => {
                    let Some(end) = self.first_line_end() else { return Ok(End::Deleted) };
                    self.pattern.drain(..=end);
                    return Ok(End::Restarted);
                }
                Function::Exchange => core::mem::swap(&mut self.pattern, &mut self.hold),
                Function::GetHold => {
                    self.pattern.clear();
                    extend(&mut self.pattern, &self.hold)?;
                }
                Function::GetHoldAfter => add_line(&mut self.pattern, &self.hold)?,
                Function::Hold => {
                    self.hold.clear();
                    extend(&mut self.hold, &self.pattern)?;
                }
                Function::HoldAfter => add_line(&mut self.hold, &self.pattern)?,
                Function::Insert(text) => self.output.write(text),
                Function::Next | Function::NextAfter => {
                    if self.input.is_last()? {
                        return Ok(End::Quit);
                    }
                    if let Function::Next = command.function {
                        self.write_unless_quiet();
                        self.pattern.clear();
                    } else {
                        extend(&mut self.pattern, b"\n")?;
                    }
                    self.write_appended();
                    self.read_line()?;
                }
                Function::Number => self.write_number(),
                Function::Print => self.write_pattern(),
                Function::PrintLine => {
                    let end = self.first_line_end().unwrap_or(self.pattern.len());
                    self.output.write(&self.pattern[..end]);
                    self.output.write(b"\n");
                }
                Function::Quit => return Ok(End::Quit),
                Function::ReadFile(name) => self.append(Appended::File(name))?,
                Function::Substitute(substitution) => self.substitute(substitution)?,
                Function::Transliterate(pairs) => self.transliterate(pairs)?,
                Function::WriteFile(file) => self.write_file(*file)?,
            }
        }
        Ok(End::Reached)
    }

    fn count_work(&mut self) -> Result<(), Error> {
        if let Some(left) = &mut self.work {
            let work = 1 + self.pattern.len() + self.hold.len();
            *left = left.checked_sub(work).ok_or_else(|| Error::new(TOO_MUCH_WORK))?;
        }
        Ok(())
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
    /// ends at a number is also over when `n` or `N` has read past that line.
    fn is_in_range(&mut self, at: usize, first: &Address, second: &Address) -> Result<bool, Error> {
        let is_past = matches!(second, Address::Number(number) if *number < self.number);
        if self.in_range[at] && !is_past {
            self.in_range[at] = !self.matches(second)?;
            return Ok(true);
        }
        if self.in_range[at]
            && let Some(text) = self.change(at)
        {
            self.output.write(text);
        }
        let is_first = self.matches(first)?;
        let is_only = matches!(second, Address::Number(number) if *number <= self.number);
        self.in_range[at] = is_first && !is_only;
        Ok(is_first)
    }

    /// The text to write at the end of a range of the command at the index `at`.
    fn change(&self, at: usize) -> Option<&'a [u8]> {
        match &self.script.commands[at] {
            Command { is_negated: false, function: Function::Change(text), .. } => Some(text),
            _ => None,
        }
    }

    /// Write the text of each `c` whose range has not ended when the input has.
    fn end_changes(&mut self) -> Result<(), Error> {
        for at in 0..self.in_range.len() {
            if self.in_range[at]
                && let Some(text) = self.change(at)
                && self.input.is_last()?
            {
                self.in_range[at] = false;
                self.output.write(text);
            }
        }
        Ok(())
    }

    fn matches(&mut self, address: &Address) -> Result<bool, Error> {
        match address {
            Address::Number(number) => Ok(*number == self.number),
            Address::Last => self.input.is_last(),
            Address::Match(regexp) => Ok(regexp.find(&self.pattern).is_some()),
        }
    }

    /// Where the first newline of the pattern space is.
    fn first_line_end(&self) -> Option<usize> {
        self.pattern.iter().position(|&byte| byte == b'\n')
    }

    /// Add the next line to the pattern space, or say that there is none.
    fn read_line(&mut self) -> Result<bool, Error> {
        let Some(line) = self.input.next_line()? else { return Ok(false) };
        self.number += 1;
        extend(&mut self.pattern, line)?;
        Ok(true)
    }

    fn substitute(&mut self, substitution: &Substitution) -> Result<(), Error> {
        let Substitution { regexp, replacement, is_global, is_printed, file } = substitution;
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
        self.is_substituted = true;
        if *is_printed {
            self.write_pattern();
        }
        file.map_or(Ok(()), |file| self.write_file(file))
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

    /// Add to what is written before the next line is read.
    fn append(&mut self, appended: Appended<'a>) -> Result<(), Error> {
        self.appended.try_reserve(1).map_err(|_| regexp::Error::NoMemory)?;
        self.appended.push(appended);
        Ok(())
    }

    fn write_appended(&mut self) {
        for appended in self.appended.drain(..) {
            match appended {
                Appended::Text(text) => self.output.write(text),
                Appended::File(name) => self.files.read(name, self.output),
            }
        }
    }

    /// Add the pattern space to the file of the index `file`.
    fn write_file(&mut self, file: usize) -> Result<(), Error> {
        self.files.append(file, &self.pattern)?;
        self.files.append(file, b"\n")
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

/// Add a newline and `line` to `out`.
fn add_line(out: &mut Vec<u8>, line: &[u8]) -> Result<(), Error> {
    extend(out, b"\n")?;
    extend(out, line)
}

fn extend(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    out.try_reserve(bytes.len()).map_err(|_| regexp::Error::NoMemory)?;
    out.extend_from_slice(bytes);
    Ok(())
}
