//! Reading commands.
//!
//! All commands are in one list, each before those that are in it, so that running them needs no
//! pointers.  Every expression is compiled here, and an empty one is the last that was read
//! before it.

use alloc::vec::Vec;
use core::ops::Range;

use edittext::{Address, Patterns, delimited};
use regexp::Regexp;

use crate::{Error, FileCommand, MAX_COMMANDS, MAX_DEPTH, MAX_SOURCE};

pub struct Node {
    /// Where it starts in the source.
    pub at: usize,
    pub address: Option<Place>,
    pub kind: Kind,
    /// The number of the first command after it that isn't in it.
    pub end: usize,
}

/// An address in the source.
#[derive(Clone)]
pub struct Place {
    pub source: Range<usize>,
    /// The number of its [`Seek`], if it has expressions.
    pub seek: Option<usize>,
}

/// What is needed to look for an address with expressions.
pub struct Seek {
    pub patterns: Patterns,
    /// What an empty expression at its start stands for, when a later one would take the
    /// place of that.
    pub first: Option<Vec<u8>>,
    /// The work to compile what isn't kept.
    pub work: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    Before,
    After,
    Instead,
}

/// Expressions are their numbers, and texts where they are in [`Program::texts`].
#[derive(Clone)]
pub enum Kind {
    Select,
    Insert { side: Side, text: Range<usize> },
    Delete,
    Substitute { regexp: usize, text: Range<usize>, nth: usize, is_all: bool },
    Copy { to: Place, is_move: bool },
    Print,
    Where { is_characters: bool },
    Mark,
    Each { regexp: usize, is_between: bool },
    If { regexp: usize, is_not: bool },
    Block,
    Windows { regexp: Option<usize>, is_not: bool },
    Menu,
    Undo(isize),
    Read { name: Range<usize> },
    Write { name: Range<usize> },
    File { command: FileCommand, names: Range<usize> },
    Shell { first: u8, line: Range<usize> },
}

#[derive(Default)]
pub struct Program {
    pub nodes: Vec<Node>,
    pub regexps: Vec<Regexp>,
    pub seeks: Vec<Seek>,
    pub texts: Vec<u8>,
}

/// What a command is in.
#[derive(Clone, Copy, Default)]
struct Inside {
    depth: usize,
    /// Something that looks for places again after it.
    is_held: bool,
    is_windows: bool,
}

pub struct Parser<'a> {
    source: &'a [u8],
    at: usize,
    /// Where the command starts that is being read.
    pub begun: usize,
    program: Program,
    /// The last expression.
    last: &'a [u8],
}

const NEWLINE: u8 = b'\n';

/// What `x` looks for by itself.
const LINE: &[u8] = b".*\\n";

impl<'a> Parser<'a> {
    pub fn new(source: &'a [u8], last: &'a [u8]) -> Parser<'a> {
        Parser { source, at: 0, begun: 0, program: Program::default(), last }
    }

    /// Read all commands, and return them with the last expression.  After an error
    /// `begun` is the command that has it.
    pub fn parse(&mut self) -> Result<(Program, &'a [u8]), Error> {
        if self.source.len() > MAX_SOURCE {
            return Err(Error::TooLong);
        }
        while self.skip_lines().is_some() {
            self.command(Inside::default())?;
        }
        let nodes = &self.program.nodes;
        let shell = nodes.iter().find(|node| matches!(node.kind, Kind::Shell { .. }));
        if let Some(shell) = shell.filter(|_| nodes.len() > 1) {
            self.begun = shell.at;
            return Err(Error::NotAlone);
        }
        Ok((core::mem::take(&mut self.program), self.last))
    }

    fn peek(&self) -> Option<u8> {
        self.source.get(self.at).copied()
    }

    /// Go to what is not a blank, and return that if it is no newline.
    fn skip_blanks(&mut self) -> Option<u8> {
        while self.peek().is_some_and(|byte| byte != NEWLINE && byte.is_ascii_whitespace()) {
            self.at += 1;
        }
        self.peek().filter(|&byte| byte != NEWLINE)
    }

    fn skip_lines(&mut self) -> Option<u8> {
        while self.skip_blanks().is_none() && self.peek().is_some() {
            self.at += 1;
        }
        self.peek()
    }

    /// Expect the end of a line.
    fn end(&mut self) -> Result<(), Error> {
        if self.skip_blanks().is_some() {
            return Err(Error::NotEnded);
        }
        self.at = self.source.len().min(self.at + 1);
        Ok(())
    }

    /// The name after a command, or an empty one.
    fn name(&mut self) -> Result<Range<usize>, Error> {
        if self.peek().is_some_and(|byte| !byte.is_ascii_whitespace()) {
            return Err(Error::NotEnded);
        }
        Ok(self.line())
    }

    /// The rest of the line, without the blanks around it.
    fn line(&mut self) -> Range<usize> {
        self.skip_blanks();
        let rest = &self.source[self.at..];
        let len = rest.iter().position(|&byte| byte == NEWLINE).unwrap_or(rest.len());
        let line = self.at..self.at + rest[..len].trim_ascii_end().len();
        self.at += len;
        line
    }

    fn add(&mut self, at: usize, address: Option<Place>, kind: Kind) -> Result<usize, Error> {
        let nodes = &mut self.program.nodes;
        if nodes.len() >= MAX_COMMANDS {
            return Err(Error::TooManyCommands);
        }
        nodes.try_reserve(1).map_err(|_| Error::NoMemory)?;
        nodes.push(Node { at, address, kind, end: nodes.len() + 1 });
        Ok(nodes.len() - 1)
    }

    /// Read a command that begins here, with its newline.
    fn command(&mut self, inside: Inside) -> Result<(), Error> {
        let start = self.at;
        self.begun = start;
        if inside.depth >= MAX_DEPTH {
            return Err(Error::TooDeep);
        }
        let address = self.place()?;
        let Some(name) = self.skip_blanks() else {
            self.add(start, address, Kind::Select)?;
            return self.end();
        };
        self.at += 1;
        let is_free =
            b"XYbBDefnuq".contains(&name) || self.source[self.at - 1..].starts_with(b"cd");
        if is_free && address.is_some() {
            return Err(Error::HasAddress);
        }
        if b"bBDefnu".contains(&name) && inside.is_held {
            return Err(Error::NotHere);
        }
        let kind = match name {
            b'c' if is_free => return Err(Error::ChangeDirectory),
            b'a' => Kind::Insert { side: Side::After, text: self.text()? },
            b'i' => Kind::Insert { side: Side::Before, text: self.text()? },
            b'c' => Kind::Insert { side: Side::Instead, text: self.text()? },
            b'd' => Kind::Delete,
            b's' => self.substitute()?,
            b'm' | b't' => {
                self.skip_blanks();
                let to = self.place()?.ok_or(Error::NoAddress)?;
                Kind::Copy { to, is_move: name == b'm' }
            }
            b'p' => Kind::Print,
            b'=' => {
                let is_characters = self.peek() == Some(b'#');
                self.at += usize::from(is_characters);
                Kind::Where { is_characters }
            }
            b'k' => Kind::Mark,
            b'n' => Kind::Menu,
            b'u' => Kind::Undo(self.count()?),
            b'r' => Kind::Read { name: self.name()? },
            b'w' => Kind::Write { name: self.name()? },
            b'b' => Kind::File { command: FileCommand::Go, names: self.names()? },
            b'B' => Kind::File { command: FileCommand::Open, names: self.names()? },
            b'D' => Kind::File { command: FileCommand::Close, names: self.names()? },
            b'e' => Kind::File { command: FileCommand::Load, names: self.name()? },
            b'f' => Kind::File { command: FileCommand::Name, names: self.name()? },
            b'q' => return Err(Error::Quit),
            b'|' | b'<' | b'>' | b'!' => {
                let line = self.line();
                if name == b'!' || inside.depth > 0 {
                    return Err(Error::NotAlone);
                }
                Kind::Shell { first: name, line }
            }
            b'x' | b'y' | b'g' | b'v' | b'X' | b'Y' | b'{' => {
                return self.outer(start, address, name, inside);
            }
            b'}' => return Err(Error::Unopened),
            _ => return Err(Error::Unknown),
        };
        self.add(start, address, kind)?;
        self.end()
    }

    /// Read a command that has others in it.
    fn outer(
        &mut self,
        start: usize,
        address: Option<Place>,
        name: u8,
        inside: Inside,
    ) -> Result<(), Error> {
        let is_windows = matches!(name, b'X' | b'Y');
        if is_windows && inside.is_windows {
            return Err(Error::WindowsInWindows);
        }
        if is_windows && inside.is_held {
            return Err(Error::NotHere);
        }
        let regexp = if name == b'{' { None } else { self.expression(name)? };
        let kind = match (name, regexp) {
            (b'x' | b'y', Some(regexp)) => Kind::Each { regexp, is_between: name == b'y' },
            (b'g' | b'v', Some(regexp)) => Kind::If { regexp, is_not: name == b'v' },
            (b'X', regexp) => Kind::Windows { regexp, is_not: false },
            (b'Y', Some(_)) => Kind::Windows { regexp, is_not: true },
            (b'{', _) => Kind::Block,
            _ => return Err(Error::NoExpression),
        };
        let node = self.add(start, address, kind)?;
        let inside = Inside {
            depth: inside.depth + 1,
            is_held: inside.is_held || matches!(name, b'x' | b'y' | b'{'),
            is_windows: inside.is_windows || is_windows,
        };
        if name == b'{' {
            while self.skip_lines().ok_or(Error::Unclosed)? != b'}' {
                self.command(inside)?;
            }
            self.at += 1;
            self.end()?;
        } else if self.skip_blanks().is_some() {
            self.command(inside)?;
        } else {
            let kind = match name {
                b'x' | b'y' => Kind::Print,
                b'X' | b'Y' => Kind::File { command: FileCommand::Name, names: 0..0 },
                _ => return Err(Error::NoCommand),
            };
            self.add(start, None, kind)?;
            self.end()?;
        }
        self.program.nodes[node].end = self.program.nodes.len();
        Ok(())
    }

    /// An address, if one begins here.
    fn place(&mut self) -> Result<Option<Place>, Error> {
        let Some(address) = Address::parse(&self.source[self.at..]) else { return Ok(None) };
        let source = self.at..self.at + address.as_bytes().len();
        let (mut count, mut work, mut is_first_empty) = (0, 0, false);
        let before = self.last;
        for pattern in address.expressions() {
            is_first_empty |= count == 0 && pattern.is_empty();
            count += 1;
            if !pattern.is_empty() {
                drop(Regexp::new(pattern)?);
                self.last = pattern;
            }
            if self.last.is_empty() {
                return Err(edittext::AddressError::NoExpression.into());
            }
            work += 2000 + 64 * self.last.len() as u64;
        }
        let mut seek = None;
        if count > 0 {
            let mut patterns = Patterns::default();
            patterns.set_last(before)?;
            let first = (is_first_empty && count > 1).then(|| copied(before)).transpose()?;
            let work = if count > 1 { work } else { 0 };
            let seeks = &mut self.program.seeks;
            seeks.try_reserve(1).map_err(|_| Error::NoMemory)?;
            seeks.push(Seek { patterns, first, work });
            seek = Some(seeks.len() - 1);
        }
        self.at = source.end;
        Ok(Some(Place { source, seek }))
    }

    /// The delimiter that is here.
    fn delimiter(&mut self) -> Result<u8, Error> {
        let is_right = |byte: &u8| byte.is_ascii_punctuation() && *byte != b'\\';
        let delimiter = self.peek().filter(is_right).ok_or(Error::NoDelimiter)?;
        self.at += 1;
        Ok(delimiter)
    }

    /// The number of the expression after the command `name`, if there is one.
    fn expression(&mut self, name: u8) -> Result<Option<usize>, Error> {
        let next = self.peek();
        if next.is_none_or(|byte| byte.is_ascii_whitespace() || byte.is_ascii_alphanumeric()) {
            let is_line = name == b'x';
            return is_line.then(|| self.compile(LINE)).transpose();
        }
        let delimiter = self.delimiter()?;
        Ok(Some(self.pattern(delimiter)?))
    }

    /// Compile what is here up to a delimiter, which is passed too.
    fn pattern(&mut self, delimiter: u8) -> Result<usize, Error> {
        let source = self.source;
        let (len, is_closed) = delimited(&source[self.at..], delimiter);
        let pattern = &source[self.at..self.at + len];
        if !pattern.is_empty() {
            self.last = pattern;
        }
        if self.last.is_empty() {
            return Err(edittext::AddressError::NoExpression.into());
        }
        let number = self.compile(self.last)?;
        self.at += len + usize::from(is_closed);
        Ok(number)
    }

    fn compile(&mut self, pattern: &[u8]) -> Result<usize, Error> {
        let regexps = &mut self.program.regexps;
        regexps.try_reserve(1).map_err(|_| Error::NoMemory)?;
        regexps.push(Regexp::new(pattern)?);
        Ok(regexps.len() - 1)
    }

    fn substitute(&mut self) -> Result<Kind, Error> {
        let is_counted = self.peek().is_some_and(|byte| byte.is_ascii_digit());
        let nth = if is_counted { self.number()?.max(0) as usize } else { 1 };
        if nth == 0 {
            return Err(Error::BadNumber);
        }
        let delimiter = self.delimiter()?;
        let regexp = self.pattern(delimiter)?;
        let text = self.delimited_text(delimiter, true)?;
        let is_all = self.peek() == Some(b'g');
        self.at += usize::from(is_all);
        Ok(Kind::Substitute { regexp, text, nth, is_all })
    }

    /// The text after `a`, `i` or `c`.
    fn text(&mut self) -> Result<Range<usize>, Error> {
        if !self.peek().is_none_or(|byte| byte.is_ascii_whitespace()) {
            let delimiter = self.delimiter()?;
            return self.delimited_text(delimiter, false);
        }
        if self.skip_blanks().is_some() || self.peek().is_none() {
            return Err(Error::NoDelimiter);
        }
        self.at += 1;
        let start = self.program.texts.len();
        while self.at < self.source.len() {
            let rest = &self.source[self.at..];
            let len = rest.iter().position(|&byte| byte == NEWLINE).unwrap_or(rest.len());
            self.at += len;
            if rest[..len] == *b"." {
                break;
            }
            self.at = self.source.len().min(self.at + 1);
            self.put(&rest[..len])?;
            self.put(b"\n")?;
        }
        Ok(start..self.program.texts.len())
    }

    /// The text up to a delimiter or the end of the line.  That of `s` keeps each `\` but in `\n`.
    fn delimited_text(&mut self, delimiter: u8, is_kept: bool) -> Result<Range<usize>, Error> {
        let start = self.program.texts.len();
        while let Some(byte) = self.peek().filter(|&byte| byte != NEWLINE) {
            self.at += 1;
            if byte == delimiter {
                break;
            }
            if byte != b'\\' {
                self.put(&[byte])?;
                continue;
            }
            let next = self.peek().filter(|&next| next != NEWLINE);
            self.at += usize::from(next.is_some());
            match next {
                Some(b'n') => self.put(b"\n")?,
                Some(next) if next == delimiter && !is_kept => self.put(&[next])?,
                Some(next) => self.put(&[byte, next])?,
                None if is_kept => return Err(regexp::Error::TrailingBackslash.into()),
                None => self.put(&[byte])?,
            }
        }
        Ok(start..self.program.texts.len())
    }

    fn put(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let texts = &mut self.program.texts;
        texts.try_reserve(bytes.len()).map_err(|_| Error::NoMemory)?;
        texts.extend_from_slice(bytes);
        Ok(())
    }

    fn number(&mut self) -> Result<isize, Error> {
        let rest = &self.source[self.at..];
        let digits = &rest[usize::from(rest.starts_with(b"-"))..];
        let count = digits.iter().take_while(|byte| byte.is_ascii_digit()).count();
        let len = rest.len() - digits.len() + count;
        let number = core::str::from_utf8(&rest[..len]).ok().and_then(|text| text.parse().ok());
        self.at += len;
        number.ok_or(Error::BadNumber)
    }

    /// The number after `u`.
    fn count(&mut self) -> Result<isize, Error> {
        if self.skip_blanks().is_some() { self.number() } else { Ok(1) }
    }

    fn names(&mut self) -> Result<Range<usize>, Error> {
        let names = self.name()?;
        if self.source[names.clone()].starts_with(b"<") {
            return Err(Error::NamesOfProgram);
        }
        Ok(names)
    }
}

pub fn copied(bytes: &[u8]) -> Result<Vec<u8>, Error> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len()).map_err(|_| Error::NoMemory)?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}
