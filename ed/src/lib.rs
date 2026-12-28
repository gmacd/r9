//! Plan 9's `ed`: an editor of lines that is given commands a line at a time.
//!
//! An [`Editor`] has a buffer, which is a copy of a file's lines, and the current line,
//! dot, which is 0 when there is none.  It reaches files, the terminal and the shell
//! through a [`World`].  What it cannot do it answers with `?`, or `?name` when a file
//! cannot be used.  A command that failed has not changed the buffer, though it may have
//! set dot at a `;`, the last expression or the remembered file.  Only a `g` can fail
//! halfway, and an interrupt ends a command between two lines that it prints.
//!
//! # Commands
//!
//! A command is `[address [, address]] letter [argument]`, with blanks anywhere between
//! those.  The list of a `g` or `v`, and the new text of an `s`, go on with the next line
//! when a line of them ends in a `\` that has none before it to escape it.  Such a `\` at
//! the end of another command is an error, but a part of the name of a file, of a shell
//! command, and of a line in input mode.  What the lines are by default is in parentheses.
//!
//! | command | what it does | dot after it |
//! |---|---|---|
//! | `(.)a`, `(.)i`, `(.,.)c` | puts the lines typed next after the line, before it or in place of the lines, until a line `.` | the last line put in, or the one before where they would be |
//! | `(.,.)b` | `b[+-][size][pln]` prints a page that starts at the line, or with `-` ends there; the size, 20 at first, and the format are kept for the next | the last line printed |
//! | `(.,.)d` | deletes | the line after, or the last |
//! | `e file`, `E file` | reads the file in place of the buffer | the last line |
//! | `f file` | makes the file's name the remembered one, and prints that | |
//! | `(1,$)g/re/list`, `v` | does the list on each line that matches, or with `v` does not | |
//! | `(.,.+1)j` | joins the lines to one | that line |
//! | `(.)kx` | marks the line with the letter `x` | |
//! | `(.,.)m`addr, `t`addr | moves, or copies, the lines to after `addr` | the last line moved or copied |
//! | `(.,.)p`, `P`, `l`, `n` | prints; `l` so that every character shows, `n` with numbers | the last line printed |
//! | `q`, `Q` | quits | |
//! | `($)r file` | reads the file after the line | the last line read |
//! | `(.,.)s`n`/re/text/g` | replaces the `n`th match in each line, 1 at first, and with `g` those after it | the last line replaced |
//! | `(.,.)u` | undoes the last `s` in the first line, which must be the last line that changed | that line |
//! | `(1,$)w file`, `W` | writes the lines to the file, or adds them to it | |
//! | `($)=` | prints the line's number | |
//! | `!command` | has the shell do the rest of the line, and prints `!` | |
//! | `(.+1)` | an empty line, or one address, prints the line | that line |
//!
//! After `a b c d i j k l m n p P s t u =` there may be some of the letters `p`, `l` and
//! `n`, which print dot when the command is done.
//!
//! # Addresses
//!
//! `.` is dot, `$` the last line, a number that line, `'x` the line marked `x`, `/re/`
//! the next line that matches and `?re?` the one before, going round the ends.  After
//! any of these, or from dot, `+n` and `-n` count on or back, and `/re/` and `?re?`
//! search from there, each in its turn.  `+` and `-` alone are 1, `^` is `-`, and a
//! number after an address needs no `+`.
//!
//! Without the first of two addresses it is line 1, and without the second the last
//! line.  `;` is `,` and sets dot to the address before it.  Of more addresses than a
//! command takes the last count.
//!
//! # Expressions
//!
//! They are those of [`regexp`], and an empty one is the last there was.  A `\` before
//! the delimiter makes it an ordinary character, and the last delimiter of a line can
//! be left out; in `s` that prints the line.  The new text of `s` is as in
//! [`regexp::substitute`], and a newline in it, written with a `\` before, splits the
//! line.  `u` does not join it again.
//!
//! # Lists
//!
//! `g` marks the lines first.  Each line of the list but the last ends in `\`; a `\`
//! that is to stay there is written `\\`, as in `s/a/x\\\`, which splits a line.  An empty
//! list is `p`.  Input at the end of a list needs no `.`.  An `s` that finds nothing is
//! no error in a list, and there is no `g` or `v` in one.
//!
//! # Files
//!
//! `e`, `E` and `f` have the name of their file remembered, and so do `r`, `w` and `W`
//! when there is none yet.  A command without a name takes that one.  A name is all that
//! is left of the line after the blanks.  What is read loses its NULs.  What follows its
//! last newline is a line too, unlike in Plan 9, and is written with a newline.  A file that
//! cannot be read leaves the buffer as it is.  The number printed is that of the bytes read,
//! without the NULs, or written.
//!
//! `q` and `e` fail when the buffer has changed since the last `w` of all of it, `e` or
//! `E`, but not when the same command comes again as the next one.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod buffer;
mod cursor;
mod print;

#[cfg(test)]
mod tests;

use alloc::collections::TryReserveError;
use alloc::{format, rc::Rc, string::String, vec::Vec};

use regexp::{Regexp, substitute};

use buffer::{Buffer, Id};
use cursor::{Cursor, Field};
use print::Format;

/// What an editor reaches outside itself.
pub trait World {
    /// Print `bytes`.
    fn print(&mut self, bytes: &[u8]);

    /// Give what is in the file `name` to `take`, in pieces of any size, until it
    /// returns false.
    fn read(&mut self, name: &str, take: &mut dyn FnMut(&[u8]) -> bool) -> Result<(), Failed>;

    /// Write the `pieces` to the file `name`, in place of what is there or after it.
    /// The file is created when there is none.
    fn write(
        &mut self,
        name: &str,
        is_appended: bool,
        pieces: &mut dyn Iterator<Item = &[u8]>,
    ) -> Result<(), Failed>;

    /// Have the shell do `command`.  It fails when there is no shell.
    fn shell(&mut self, command: &str) -> Result<(), Failed>;

    /// Whether there was an interrupt since this was last asked.
    fn is_interrupted(&mut self) -> bool;
}

/// A [`World`] could not do what was asked.
#[derive(Debug)]
pub struct Failed;

/// Why a command ended early.
enum Error {
    Command,
    File(String),
}

impl From<TryReserveError> for Error {
    fn from(_: TryReserveError) -> Error {
        Error::Command
    }
}

impl From<regexp::Error> for Error {
    fn from(_: regexp::Error) -> Error {
        Error::Command
    }
}

impl From<Failed> for Error {
    fn from(_: Failed) -> Error {
        Error::Command
    }
}

/// An editor.
pub struct Editor {
    is_quiet: bool,
    buffer: Buffer,
    /// The current line, or 0.
    dot: usize,
    /// The lines marked `a` to `z`.
    marks: [Option<Id>; 26],
    undo: Option<Undo>,
    /// The remembered file.
    name: Option<String>,
    is_changed: bool,
    /// The letter of the last command, when that failed because of what is not written.
    refused: Option<u8>,
    /// The last expression, and how it was written.
    regexp: Option<(Vec<u8>, Rc<Regexp>)>,
    page: usize,
    page_format: Format,
    input: Option<Input>,
    /// The lines so far of a command that goes on.
    partial: Vec<u8>,
    is_in_list: bool,
    is_over: bool,
}

/// The text of a line before the last substitution.
struct Undo {
    id: Id,
    text: Vec<u8>,
}

/// Input mode.
struct Input {
    /// The line that the next one goes after.
    at: usize,
    /// How to print dot at the end.
    format: Option<Format>,
}

/// The addresses of a command: the last two there were.
#[derive(Clone, Copy)]
enum Addresses {
    None,
    One(usize),
    Two(usize, usize),
}

impl Editor {
    /// An editor with an empty buffer.  One that `is_quiet` prints no counts, and no
    /// `!` after a shell command.
    pub fn new(is_quiet: bool) -> Editor {
        Editor {
            is_quiet,
            buffer: Buffer::default(),
            dot: 0,
            marks: [None; 26],
            undo: None,
            name: None,
            is_changed: false,
            refused: None,
            regexp: None,
            page: 20,
            page_format: Format::default(),
            input: None,
            partial: Vec::new(),
            is_in_list: false,
            is_over: false,
        }
    }

    /// Take a line that was typed, without its newline.  Returns false when it quits.
    pub fn line(&mut self, line: &[u8], world: &mut dyn World) -> bool {
        let done = self.feed(line, world);
        self.answer(done, world);
        !self.is_over
    }

    /// Edit the file `name`, as `e` does.
    pub fn edit(&mut self, name: &str, world: &mut dyn World) {
        self.name = Some(name.into());
        let done = self.load(name, world);
        self.answer(done, world);
    }

    /// Have `name` the remembered file.
    pub fn set_name(&mut self, name: &str) {
        self.name = Some(name.into());
    }

    /// Go back to taking commands, for an interrupt that came between two lines.
    pub fn interrupt(&mut self, world: &mut dyn World) {
        self.answer(Err(Error::Command), world);
    }

    /// Whether the buffer has changes that are not written.
    pub fn is_changed(&self) -> bool {
        self.is_changed
    }

    /// When a command was not `done`, print why and forget what was begun.
    fn answer(&mut self, done: Result<(), Error>, world: &mut dyn World) {
        let Err(err) = done else { return };
        self.input = None;
        self.partial.clear();
        match err {
            Error::Command => world.print(b"?\n"),
            Error::File(name) => world.print(format!("?{name}\n").as_bytes()),
        }
    }

    /// Take a line that was typed or is in a list.
    fn feed(&mut self, line: &[u8], world: &mut dyn World) -> Result<(), Error> {
        if self.input.is_some() {
            return self.take_input(line, world);
        }
        self.partial.try_reserve(line.len() + 1)?;
        self.partial.extend_from_slice(line);
        if trailing_backslashes(line) % 2 == 1 && Cursor::new(&self.partial).goes_on()? {
            self.partial.push(b'\n');
            return Ok(());
        }
        let command = core::mem::take(&mut self.partial);
        self.command(&mut Cursor::new(&command), world)
    }

    fn command(&mut self, cursor: &mut Cursor, world: &mut dyn World) -> Result<(), Error> {
        let refused = self.refused.take();
        let addresses = self.addresses(cursor)?;
        let dot = self.dot;
        let Some(letter) = cursor.next() else {
            let at = self.one(addresses, dot + 1)?;
            return self.print(at, at, Format::default(), world);
        };
        match letter {
            b'a' | b'i' => {
                let at = self.one_or_zero(addresses, dot)?;
                let format = cursor.format()?;
                self.start_input(if letter == b'a' { at } else { at.saturating_sub(1) }, format);
                return Ok(());
            }
            b'c' => {
                let (first, last) = self.two(addresses, dot, dot)?;
                let format = cursor.format()?;
                self.delete(first, last);
                self.start_input(first - 1, format);
                return Ok(());
            }
            b'b' => return self.browse(addresses, cursor, world),
            b'p' | b'P' | b'l' | b'n' => {
                let (first, last) = self.two(addresses, dot, dot)?;
                let mut format = cursor.format()?.unwrap_or_default();
                format.is_listed |= letter == b'l';
                format.is_numbered |= letter == b'n';
                return self.print(first, last, format, world);
            }
            b'e' | b'E' => {
                none(addresses)?;
                let name = self.file_name(cursor)?;
                if letter == b'e' {
                    self.ask(letter, refused)?;
                }
                self.name = Some(name.clone());
                return self.load(&name, world);
            }
            b'f' => {
                none(addresses)?;
                if cursor.peek().is_some() {
                    self.name = Some(self.file_name(cursor)?);
                }
                let name = self.name.as_deref().unwrap_or("");
                world.print(format!("{name}\n").as_bytes());
                return Ok(());
            }
            b'q' | b'Q' => {
                none(addresses)?;
                cursor.end()?;
                if letter == b'q' {
                    self.ask(letter, refused)?;
                }
                self.is_over = true;
                return Ok(());
            }
            b'r' => {
                let at = self.one_or_zero(addresses, self.buffer.len())?;
                let name = self.file_name(cursor)?;
                self.name.get_or_insert_with(|| name.clone());
                return self.read(at, &name, world);
            }
            b'w' | b'W' => return self.write(addresses, letter == b'W', cursor, world),
            b'g' | b'v' => return self.global(addresses, letter == b'g', cursor, world),
            b'!' => {
                none(addresses)?;
                let command = core::str::from_utf8(cursor.rest()).map_err(|_| Error::Command)?;
                world.shell(command)?;
                if !self.is_quiet {
                    world.print(b"!\n");
                }
                return Ok(());
            }
            _ => {}
        }
        let format = match letter {
            b'd' => {
                let (first, last) = self.two(addresses, dot, dot)?;
                let format = cursor.format()?;
                if format.is_some() && last - first + 1 == self.buffer.len() {
                    return Err(Error::Command);
                }
                self.delete(first, last);
                self.dot = first.min(self.buffer.len());
                format
            }
            b'j' => {
                let (first, last) = self.two(addresses, dot, dot + 1)?;
                let format = cursor.format()?;
                self.join(first, last)?;
                format
            }
            b'k' => {
                let at = self.one(addresses, dot)?;
                cursor.skip_blanks();
                let mark = cursor.next().and_then(mark_index).ok_or(Error::Command)?;
                let format = cursor.format()?;
                self.marks[mark] = Some(self.buffer.id(at));
                format
            }
            b'm' | b't' => {
                let (first, last) = self.two(addresses, dot, dot)?;
                let to = self.address(cursor)?.ok_or(Error::Command)?;
                let format = cursor.format()?;
                if letter == b'm' {
                    self.move_lines(first, last, to)?;
                } else {
                    self.copy_lines(first, last, to)?;
                }
                format
            }
            b's' => {
                let (first, last) = self.two(addresses, dot, dot)?;
                self.substitute(first, last, cursor)?
            }
            b'u' => {
                let (first, _) = self.two(addresses, dot, dot)?;
                let format = cursor.format()?;
                let id = self.buffer.id(first);
                let undo = self.undo.take_if(|undo| undo.id == id).ok_or(Error::Command)?;
                self.buffer.replace(first, undo.text);
                self.dot = first;
                self.is_changed = true;
                format
            }
            b'=' => {
                let at = self.one_or_zero(addresses, self.buffer.len())?;
                let format = cursor.format()?;
                world.print(format!("{at}\n").as_bytes());
                format
            }
            _ => return Err(Error::Command),
        };
        self.print_dot(format, world)
    }

    /// Read the addresses before a command.
    fn addresses(&mut self, cursor: &mut Cursor) -> Result<Addresses, Error> {
        let mut address = self.address(cursor)?;
        let mut before = None;
        while let Some(separator @ (b',' | b';')) = cursor.peek() {
            cursor.next();
            let default =
                if before.is_none() { 1.min(self.buffer.len()) } else { self.buffer.len() };
            let first = address.unwrap_or(default);
            if separator == b';' {
                self.dot = first;
            }
            before = Some(first);
            address = self.address(cursor)?;
        }
        match (before, address) {
            (None, None) => Ok(Addresses::None),
            (None, Some(address)) => Ok(Addresses::One(address)),
            (Some(first), last) => {
                let last = last.unwrap_or(self.buffer.len());
                if last < first { Err(Error::Command) } else { Ok(Addresses::Two(first, last)) }
            }
        }
    }

    /// Read one address, a line or 0, if there is one.
    fn address(&mut self, cursor: &mut Cursor) -> Result<Option<usize>, Error> {
        let mut at: Option<i64> = None;
        loop {
            cursor.skip_blanks();
            let from = at.unwrap_or(self.dot as i64);
            let letter = cursor.peek();
            at = Some(match letter {
                Some(b'0'..=b'9') => at.unwrap_or(0).saturating_add(count(cursor)),
                Some(b'+' | b'-' | b'^') => {
                    cursor.next();
                    cursor.skip_blanks();
                    let count = count(cursor);
                    from.saturating_add(if letter == Some(b'+') { count } else { -count })
                }
                Some(delimiter @ (b'/' | b'?')) => {
                    cursor.next();
                    let regexp = self.regexp(cursor.field(&[delimiter])?.text)?;
                    self.search(&regexp, self.line_or_zero(from)?, delimiter == b'/')? as i64
                }
                Some(b'.') if at.is_none() => {
                    cursor.next();
                    self.dot as i64
                }
                Some(b'$') if at.is_none() => {
                    cursor.next();
                    self.buffer.len() as i64
                }
                Some(b'\'') if at.is_none() => {
                    cursor.next();
                    let mark = cursor.next().and_then(mark_index).ok_or(Error::Command)?;
                    let id = self.marks[mark].ok_or(Error::Command)?;
                    self.buffer.find(id, self.dot).ok_or(Error::Command)? as i64
                }
                _ => break,
            });
        }
        at.map(|at| self.line_or_zero(at)).transpose()
    }

    fn line_or_zero(&self, at: i64) -> Result<usize, Error> {
        let at = usize::try_from(at).map_err(|_| Error::Command)?;
        if at <= self.buffer.len() { Ok(at) } else { Err(Error::Command) }
    }

    /// The next line after `from` that `regexp` matches, or the one before.
    fn search(&self, regexp: &Regexp, from: usize, is_forward: bool) -> Result<usize, Error> {
        let len = self.buffer.len();
        let is_match = |at: &usize| regexp.find(self.buffer.line(*at)).is_some();
        let found = if is_forward {
            (from + 1..=len).chain(1..=from).find(is_match)
        } else {
            (1..from).rev().chain((from.max(1)..=len).rev()).find(is_match)
        };
        found.ok_or(Error::Command)
    }

    /// Compile `pattern`, or take the last expression when it is empty or the same.
    fn regexp(&mut self, pattern: Vec<u8>) -> Result<Rc<Regexp>, Error> {
        if let Some((last, regexp)) = &self.regexp
            && (pattern.is_empty() || pattern == *last)
        {
            return Ok(regexp.clone());
        }
        let regexp = Rc::new(Regexp::new(&pattern)?);
        self.regexp = Some((pattern, regexp.clone()));
        Ok(regexp)
    }

    /// The one line of a command, or 0.
    fn one_or_zero(&self, addresses: Addresses, default: usize) -> Result<usize, Error> {
        let at = match addresses {
            Addresses::None => default,
            Addresses::One(at) | Addresses::Two(_, at) => at,
        };
        if at <= self.buffer.len() { Ok(at) } else { Err(Error::Command) }
    }

    /// The one line of a command.
    fn one(&self, addresses: Addresses, default: usize) -> Result<usize, Error> {
        self.one_or_zero(addresses, default)
            .and_then(|at| if at > 0 { Ok(at) } else { Err(Error::Command) })
    }

    /// The first and the last line of a command.
    fn two(
        &self,
        addresses: Addresses,
        first: usize,
        last: usize,
    ) -> Result<(usize, usize), Error> {
        let (first, last) = match addresses {
            Addresses::None => (first, last),
            Addresses::One(at) => (at, at),
            Addresses::Two(first, last) => (first, last),
        };
        if first > 0 && last <= self.buffer.len() { Ok((first, last)) } else { Err(Error::Command) }
    }

    /// The first and the last line of a command that by default is for all, of which
    /// there may be none.
    fn all(&self, addresses: Addresses) -> Result<(usize, usize), Error> {
        match (addresses, self.buffer.len()) {
            (Addresses::None | Addresses::Two(0, 0), 0) => Ok((1, 0)),
            (_, len) => self.two(addresses, 1, len),
        }
    }

    /// Fail when there are changes that are not written, unless the command `letter`
    /// was just `refused` for that.
    fn ask(&mut self, letter: u8, refused: Option<u8>) -> Result<(), Error> {
        if self.is_changed && refused != Some(letter) {
            self.refused = Some(letter);
            return Err(Error::Command);
        }
        Ok(())
    }

    /// The name of a file after a blank, or the remembered one.
    fn file_name(&self, cursor: &mut Cursor) -> Result<String, Error> {
        let rest = cursor.rest();
        let name = rest.trim_ascii_start();
        if name.is_empty() {
            return self.name.clone().ok_or(Error::Command);
        }
        if name.len() == rest.len() || name.contains(&b'\n') {
            return Err(Error::Command);
        }
        core::str::from_utf8(name).map(String::from).map_err(|_| Error::Command)
    }

    fn start_input(&mut self, at: usize, format: Option<Format>) {
        self.dot = at;
        self.input = Some(Input { at, format });
    }

    fn take_input(&mut self, line: &[u8], world: &mut dyn World) -> Result<(), Error> {
        let Some(input) = &mut self.input else { return Ok(()) };
        if line == b"." {
            return self.end_input(world);
        }
        self.buffer.insert(input.at, copy(line)?)?;
        input.at += 1;
        self.dot = input.at;
        self.is_changed = true;
        Ok(())
    }

    fn end_input(&mut self, world: &mut dyn World) -> Result<(), Error> {
        let format = self.input.take().and_then(|input| input.format);
        self.print_dot(format, world)
    }

    /// Print dot if there is a `format`.
    fn print_dot(&mut self, format: Option<Format>, world: &mut dyn World) -> Result<(), Error> {
        let Some(format) = format else { return Ok(()) };
        let at = self.one(Addresses::None, self.dot)?;
        self.print(at, at, format, world)
    }

    fn print(
        &mut self,
        first: usize,
        last: usize,
        format: Format,
        world: &mut dyn World,
    ) -> Result<(), Error> {
        for at in first..=last {
            if world.is_interrupted() {
                return Err(Error::Command);
            }
            format.print(at, self.buffer.line(at), world);
            self.dot = at;
        }
        Ok(())
    }

    fn browse(
        &mut self,
        addresses: Addresses,
        cursor: &mut Cursor,
        world: &mut dyn World,
    ) -> Result<(), Error> {
        let at = self.one(addresses, self.dot)?;
        let is_back = !cursor.skip(b'+') && cursor.skip(b'-');
        let page = cursor.number().unwrap_or(self.page);
        let format = cursor.format()?.unwrap_or(self.page_format);
        if page == 0 {
            return Err(Error::Command);
        }
        (self.page, self.page_format) = (page, format);
        let (first, last) = if is_back {
            ((at + 1).saturating_sub(page).max(1), at)
        } else {
            (at, at.saturating_add(page - 1).min(self.buffer.len()))
        };
        self.print(first, last, format, world)
    }

    fn print_count(&self, count: usize, world: &mut dyn World) {
        if !self.is_quiet {
            world.print(format!("{count}\n").as_bytes());
        }
    }

    /// Have the lines of the file `name` in place of the buffer.
    fn load(&mut self, name: &str, world: &mut dyn World) -> Result<(), Error> {
        let (buffer, count) = read_lines(name, world)?;
        self.dot = buffer.len();
        self.buffer = buffer;
        self.marks = [None; 26];
        self.undo = None;
        self.is_changed = false;
        self.print_count(count, world);
        Ok(())
    }

    /// Put the lines of the file `name` after the line `at`.
    fn read(&mut self, at: usize, name: &str, world: &mut dyn World) -> Result<(), Error> {
        let (mut lines, count) = read_lines(name, world)?;
        self.buffer.reserve(lines.len())?;
        for line in 1..=lines.len() {
            self.buffer.insert(at + line - 1, lines.replace(line, Vec::new()))?;
        }
        if lines.len() > 0 {
            self.dot = at + lines.len();
            self.is_changed = true;
        }
        self.print_count(count, world);
        Ok(())
    }

    fn write(
        &mut self,
        addresses: Addresses,
        is_appended: bool,
        cursor: &mut Cursor,
        world: &mut dyn World,
    ) -> Result<(), Error> {
        let (first, last) = self.all(addresses)?;
        let name = self.file_name(cursor)?;
        self.name.get_or_insert_with(|| name.clone());
        let lines = || (first..=last).map(|at| self.buffer.line(at));
        let mut pieces = lines().flat_map(|line| [line, b"\n"]);
        if world.write(&name, is_appended, &mut pieces).is_err() {
            return Err(Error::File(name));
        }
        self.print_count(lines().map(|line| line.len() + 1).sum(), world);
        if !is_appended && first == 1 && last == self.buffer.len() {
            self.is_changed = false;
        }
        Ok(())
    }

    /// Delete lines and what is known of them.  Dot is for the caller to set.
    fn delete(&mut self, first: usize, last: usize) {
        for _ in first..=last {
            let id = Some(self.buffer.id(first));
            for mark in self.marks.iter_mut().filter(|mark| **mark == id) {
                *mark = None;
            }
            self.undo.take_if(|undo| Some(undo.id) == id);
            self.buffer.delete(first);
        }
        self.is_changed = true;
    }

    fn join(&mut self, first: usize, last: usize) -> Result<(), Error> {
        if first < last {
            let mut joined = Vec::new();
            joined.try_reserve_exact((first..=last).map(|at| self.buffer.line(at).len()).sum())?;
            for at in first..=last {
                joined.extend_from_slice(self.buffer.line(at));
            }
            self.delete(first + 1, last);
            self.change(first, joined);
        }
        self.dot = first;
        Ok(())
    }

    /// Give the line `at` another text, and return the old one, which `u` cannot bring
    /// back.
    fn change(&mut self, at: usize, text: Vec<u8>) -> Vec<u8> {
        let id = self.buffer.id(at);
        self.undo.take_if(|undo| undo.id == id);
        self.is_changed = true;
        self.buffer.replace(at, text)
    }

    fn move_lines(&mut self, first: usize, last: usize, to: usize) -> Result<(), Error> {
        if (first..last).contains(&to) {
            return Err(Error::Command);
        }
        if to == last || to + 1 == first {
            self.dot = last;
            return Ok(());
        }
        self.buffer.move_lines(first..last + 1, to)?;
        self.dot = if to > last { to } else { to + last - first + 1 };
        self.is_changed = true;
        Ok(())
    }

    fn copy_lines(&mut self, first: usize, last: usize, to: usize) -> Result<(), Error> {
        let mut lines = Vec::new();
        lines.try_reserve_exact(last - first + 1)?;
        for at in first..=last {
            lines.push(copy(self.buffer.line(at))?);
        }
        self.buffer.reserve(lines.len())?;
        self.dot = to;
        for line in lines {
            self.buffer.insert(self.dot, line)?;
            self.dot += 1;
        }
        self.is_changed = true;
        Ok(())
    }

    /// Do the `s` that `cursor` goes on with, and return how to print dot.
    fn substitute(
        &mut self,
        first: usize,
        last: usize,
        cursor: &mut Cursor,
    ) -> Result<Option<Format>, Error> {
        cursor.skip_blanks();
        let nth = cursor.number().unwrap_or(1);
        let skipped = nth.checked_sub(1).ok_or(Error::Command)?;
        let delimiter = cursor.delimiter()?;
        let Field { text: pattern, is_closed: true } = cursor.field(delimiter)? else {
            return Err(Error::Command);
        };
        let replacement = cursor.field(delimiter)?;
        let is_global = replacement.is_closed && cursor.skip(b'g');
        let format = cursor.format()?;
        let format = if replacement.is_closed { format } else { Some(Format::default()) };
        let regexp = self.regexp(pattern)?;

        let mut changes = Vec::new();
        let mut new_lines = 0;
        let limit = if is_global { usize::MAX } else { 1 };
        for at in first..=last {
            let line = self.buffer.line(at);
            let mut text = Vec::new();
            let mut copied = None;
            for found in regexp.find_all(line).skip(skipped).take(limit) {
                extend(&mut text, &line[copied.unwrap_or(0)..found.start()])?;
                substitute(&replacement.text, &found, line, &mut text)?;
                copied = Some(found.end());
            }
            let Some(copied) = copied else { continue };
            extend(&mut text, &line[copied..])?;
            let mut pieces = Vec::new();
            if text.contains(&b'\n') {
                for piece in text.split(|&byte| byte == b'\n') {
                    pieces.try_reserve(1)?;
                    pieces.push(copy(piece)?);
                }
                new_lines += pieces.len() - 1;
                text = pieces.remove(0);
            }
            changes.try_reserve(1)?;
            changes.push((at, text, pieces));
        }
        if changes.is_empty() {
            return if self.is_in_list { Ok(None) } else { Err(Error::Command) };
        }
        self.buffer.reserve(new_lines)?;
        let mut inserted = 0;
        for (at, text, pieces) in changes {
            self.dot = at + inserted;
            let old = self.change(self.dot, text);
            self.undo = pieces.is_empty().then(|| Undo { id: self.buffer.id(self.dot), text: old });
            for piece in pieces {
                self.buffer.insert(self.dot, piece)?;
                self.dot += 1;
                inserted += 1;
            }
        }
        Ok(format)
    }

    /// Do the `g`, or the `v`, that `cursor` goes on with.
    fn global(
        &mut self,
        addresses: Addresses,
        is_match: bool,
        cursor: &mut Cursor,
        world: &mut dyn World,
    ) -> Result<(), Error> {
        if self.is_in_list {
            return Err(Error::Command);
        }
        let (first, last) = self.all(addresses)?;
        let delimiter = cursor.delimiter()?;
        let pattern = cursor.field(delimiter)?;
        let list = read_list(cursor.rest())?;
        let regexp = self.regexp(pattern.text)?;
        let mut ids = Vec::new();
        for at in first..=last {
            if regexp.find(self.buffer.line(at)).is_some() == is_match {
                ids.try_reserve(1)?;
                ids.push(self.buffer.id(at));
            }
        }
        self.buffer.mark(&ids);
        self.is_in_list = true;
        let done = self.run_list(&ids, &list, world);
        self.is_in_list = false;
        for id in ids {
            self.buffer.unmark(id);
        }
        done
    }

    /// Do `list` on each of the lines `ids` that is still marked when its turn comes.
    fn run_list(&mut self, ids: &[Id], list: &[u8], world: &mut dyn World) -> Result<(), Error> {
        let mut near = 1;
        for &id in ids {
            if world.is_interrupted() {
                return Err(Error::Command);
            }
            if !self.buffer.unmark(id) {
                continue;
            }
            near = self.buffer.find(id, near).ok_or(Error::Command)?;
            self.dot = near;
            for line in list.split(|&byte| byte == b'\n') {
                self.feed(line, world)?;
                if self.is_over {
                    return Ok(());
                }
            }
            if !self.partial.is_empty() {
                return Err(Error::Command);
            }
            self.end_input(world)?;
        }
        Ok(())
    }
}

/// Fail when there are any addresses.
fn none(addresses: Addresses) -> Result<(), Error> {
    if let Addresses::None = addresses { Ok(()) } else { Err(Error::Command) }
}

/// The number that is next, or 1.
fn count(cursor: &mut Cursor) -> i64 {
    cursor.number().map_or(1, |number| i64::try_from(number).unwrap_or(i64::MAX))
}

/// The index of the mark `letter`.
fn mark_index(letter: u8) -> Option<usize> {
    letter.is_ascii_lowercase().then(|| usize::from(letter - b'a'))
}

fn trailing_backslashes(text: &[u8]) -> usize {
    text.iter().rev().take_while(|&&byte| byte == b'\\').count()
}

/// The lines of the list `text`: before each newline of it, half of the `\` go.
fn read_list(text: &[u8]) -> Result<Vec<u8>, Error> {
    if text.is_empty() {
        return copy(b"p");
    }
    let mut list = Vec::new();
    list.try_reserve_exact(text.len())?;
    for &byte in text {
        if byte == b'\n' {
            list.truncate(list.len() - trailing_backslashes(&list).div_ceil(2));
        }
        list.push(byte);
    }
    Ok(list)
}

/// The lines of the file `name`, and how many bytes of it they are.
fn read_lines(name: &str, world: &mut dyn World) -> Result<(Buffer, usize), Error> {
    let mut lines = Buffer::default();
    let mut line = Vec::new();
    let mut count = 0;
    let mut kept = Ok(());
    let mut keep = |piece: &[u8]| -> Result<(), Error> {
        for part in piece.split_inclusive(|&byte| byte == b'\n') {
            let (text, is_ended) = match part.strip_suffix(b"\n") {
                Some(text) => (text, true),
                None => (part, false),
            };
            line.try_reserve(text.len())?;
            line.extend(text.iter().filter(|&&byte| byte != 0));
            if is_ended {
                count += line.len() + 1;
                lines.insert(lines.len(), copy(&line)?)?;
                line.clear();
            }
        }
        Ok(())
    };
    let read = world.read(name, &mut |piece| {
        kept = keep(piece);
        kept.is_ok()
    });
    kept?;
    read.map_err(|_| Error::File(name.into()))?;
    if !line.is_empty() {
        count += line.len();
        lines.insert(lines.len(), line)?;
    }
    Ok((lines, count))
}

fn copy(text: &[u8]) -> Result<Vec<u8>, Error> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(text.len())?;
    copy.extend_from_slice(text);
    Ok(copy)
}

fn extend(out: &mut Vec<u8>, text: &[u8]) -> Result<(), Error> {
    out.try_reserve(text.len())?;
    out.extend_from_slice(text);
    Ok(())
}
