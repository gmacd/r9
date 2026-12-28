//! Plan 9's `sed`: a script of addressed commands run over the lines of an input.
//! Each line is copied to a pattern space, the commands whose addresses select it run
//! in order over it, and then the pattern space is written and the cycle starts again.
//!
//! [`Script::parse`] reads a whole script — the `-e` arguments and the `-f` files
//! joined with newlines by the caller — into the commands it holds.  A command is
//! `[address [, address]] [!] function [argument ...]`, where an address is a number
//! counting input lines, `$` the last line, or `/re/` the lines a pattern matches.  The
//! expression is in the notation of the [`regexp`] crate: the first character after the
//! command opens and the first unescaped one of the same closes it, `\\` before the
//! closing one making it literal, and `//` the last expression used.  The functions of
//! this run are `p`, `d`, `q`, `=`, `n`, `s` with the flags `g` and `p`, `y`, the text
//! of `a\\`, `i\\` and `c\\`, `!`, the block `{` ... `}`, the comment `#`, the empty
//! command, and `;` between commands on a line.  The functions of the hold space, the
//! multi-line commands, the branches and the files are refused with `not yet`.
//!
//! [`Script::run`] copies each line of the [`Lines`] to the pattern space, runs the
//! commands that select it, and writes the pattern space to the [`Sink`] unless the
//! script is quiet, every line it writes ending with a newline, also the last.  The
//! text of `a\\` is written after the cycle's output and before the next line is read,
//! the text of `i\\` at once, and the text of `c\\` when the command has no address,
//! one address, or ends a range.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::{boxed::Box, format, string::String, vec, vec::Vec};
use core::cell::Cell;
use core::fmt;

use regexp::{Regexp, substitute};

/// The input lines, one at a time, without their newlines.
pub trait Lines {
    /// The next line, or `Ok(None)` at the end of the input.
    fn next_line(&mut self) -> Result<Option<&[u8]>, Error>;

    /// Whether the line [`next_line`](Lines::next_line) last gave is the last of the
    /// input.  It is asked only once a line has been given.
    fn is_last(&self) -> bool;
}

/// Where the lines a script writes go.
pub trait Sink {
    /// Add `bytes` to what is written.
    fn write(&mut self, bytes: &[u8]);
}

/// Why a script could not be parsed, or running one went wrong.
pub struct Error {
    line: usize,
    message: String,
}

impl Error {
    /// The 1-based line of the script the error is on, or 0 when it is not of one.
    pub fn line(&self) -> usize {
        self.line
    }

    /// What is wrong, in a few words.
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.line == 0 {
            f.write_str(&self.message)
        } else {
            write!(f, "line {}: {}", self.line, self.message)
        }
    }
}

impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// How a script is to be understood.
#[derive(Clone, Copy, Default)]
pub struct Options {
    /// Write no lines but those a command writes itself.
    pub quiet: bool,
    /// Every `s` replaces every match, as if it had the flag `g`.
    pub global: bool,
}

/// The commands of a script, ready to run.
pub struct Script {
    commands: Vec<Command>,
    options: Options,
}

/// One command: what it does, the addresses that select it, whether `!` turns the
/// selection around, and whether the run is now within its range.
struct Command {
    first: Option<Address>,
    second: Option<Address>,
    function: Function,
    negated: bool,
    in_range: Cell<bool>,
}

/// An address: a line number, the last line, or the lines a pattern matches.
enum Address {
    Number(usize),
    Last,
    Pattern(Box<Regexp>),
}

/// What a command does to the pattern space.
enum Function {
    Print,
    Delete,
    Quit,
    Number,
    Next,
    Replace(Box<Replace>),
    Translate(Translate),
    Append(Vec<u8>),
    Insert(Vec<u8>),
    Change(Vec<u8>),
    Block(Vec<Command>),
    None,
}

/// What an `s` command does: the expression to replace, the replacement as it is
/// written, and the flags `g` and `p`.
struct Replace {
    regexp: Regexp,
    replacement: Vec<u8>,
    global: bool,
    print: bool,
}

/// What a `y` command does: the two lists of characters to exchange, each a rune.
struct Translate {
    from: Vec<u32>,
    to: Vec<u32>,
}

impl Script {
    /// Parse `text` as a script, understood as `options` say.
    pub fn parse(text: &[u8], options: Options) -> Result<Script, Error> {
        let commands = Parser::new(text).parse()?;
        Ok(Script { commands, options })
    }

    /// Run the script over the lines of `input`, writing to `output`.
    pub fn run(&self, input: &mut dyn Lines, output: &mut dyn Sink) -> Result<(), Error> {
        reset(&self.commands);
        let mut runner = Runner {
            input,
            output,
            script: self,
            number: 0,
            pattern: Vec::new(),
            pending: Vec::new(),
            is_last: false,
            over: false,
            stop: false,
            failure: None,
        };
        loop {
            match runner.input.next_line() {
                Ok(Some(line)) => {
                    runner.number += 1;
                    runner.pattern.clear();
                    runner.pattern.extend_from_slice(line);
                    runner.pending.clear();
                    runner.over = false;
                    runner.is_last = runner.input.is_last();
                    for command in self.commands.iter() {
                        runner.cycle(command);
                        if runner.over || runner.stop {
                            break;
                        }
                    }
                }
                Ok(None) => return Ok(()),
                Err(err) => return Err(err),
            }
            if let Some(err) = runner.failure.take() {
                return Err(err);
            }
            if runner.stop {
                return Ok(());
            }
            if !runner.over && !self.options.quiet {
                runner.write_pattern();
            }
            runner.write_pending();
        }
    }
}

/// Take the range state of every command back to outside any range, so that a script
/// runs the same however often it is run.
fn reset(commands: &[Command]) {
    for command in commands {
        command.in_range.set(false);
        if let Function::Block(commands) = &command.function {
            reset(commands);
        }
    }
}

/// The state of one run: the line in hand in the pattern space, what `a\\` has set
/// aside to write after this cycle's output, and how far the run has gone.
struct Runner<'a, 'b> {
    input: &'a mut dyn Lines,
    output: &'a mut dyn Sink,
    script: &'b Script,
    number: usize,
    pattern: Vec<u8>,
    pending: Vec<u8>,
    is_last: bool,
    over: bool,
    stop: bool,
    failure: Option<Error>,
}

impl Runner<'_, '_> {
    /// Run `command` on the line in hand if its addresses select it.
    fn cycle(&mut self, command: &Command) {
        if self.selects(command) {
            self.execute(command);
        }
    }

    /// Whether `command` runs on the line in hand, updating its range state.
    fn selects(&mut self, command: &Command) -> bool {
        let first = match &command.first {
            None => return !command.negated,
            Some(first) => first,
        };
        let selected = match &command.second {
            None => self.matches(first),
            Some(second) => self.in_or_starts_range(command, first, second),
        };
        selected != command.negated
    }

    /// Whether `address` selects the line in hand.
    fn matches(&self, address: &Address) -> bool {
        match address {
            Address::Number(number) => *number == self.number,
            Address::Last => self.is_last,
            Address::Pattern(regexp) => regexp.find(&self.pattern).is_some(),
        }
    }

    /// The state of a command with two addresses: it selects the lines from the first
    /// that matches through the next that matches the second, and then looks for the
    /// first again.  The second a number not beyond the first line selected makes the
    /// range that one line.
    fn in_or_starts_range(&mut self, command: &Command, first: &Address, second: &Address) -> bool {
        if command.in_range.get() {
            let ends = self.matches(second);
            command.in_range.set(!ends);
            return true;
        }
        if !self.matches(first) {
            return false;
        }
        command.in_range.set(match second {
            Address::Number(number) => *number > self.number,
            _ => true,
        });
        true
    }

    /// Do what `command` says.
    fn execute(&mut self, command: &Command) {
        match &command.function {
            Function::Print => self.write_pattern(),
            Function::Delete => {
                self.pattern.clear();
                self.over = true;
            }
            Function::Quit => {
                if !self.script.options.quiet {
                    self.write_pattern();
                }
                self.stop = true;
            }
            Function::Number => {
                let number = format!("{}", self.number);
                self.write(number.as_bytes());
            }
            Function::Next => {
                if !self.script.options.quiet {
                    self.write_pattern();
                }
                match self.input.next_line() {
                    Ok(Some(line)) => {
                        self.number += 1;
                        self.pattern.clear();
                        self.pattern.extend_from_slice(line);
                        self.is_last = self.input.is_last();
                    }
                    Ok(None) => self.stop = true,
                    Err(err) => {
                        self.failure = Some(err);
                        self.stop = true;
                    }
                }
            }
            Function::Replace(replace) => self.replace(replace),
            Function::Translate(translate) => self.translate(translate),
            Function::Append(text) => {
                self.pending.clear();
                self.pending.extend_from_slice(text);
                self.pending.push(b'\n');
            }
            Function::Insert(text) => self.write(text),
            Function::Change(text) => {
                self.pattern.clear();
                if self.changes_text(command) {
                    self.write(text);
                }
                self.over = true;
            }
            Function::Block(commands) => {
                for command in commands.iter() {
                    self.cycle(command);
                    if self.over || self.stop {
                        return;
                    }
                }
            }
            Function::None => {}
        }
    }

    /// Whether the text of a `c` command is written: it has no address, one address, or
    /// it is at the end of its range.
    fn changes_text(&self, command: &Command) -> bool {
        match (&command.first, &command.second) {
            (None, _) | (Some(_), None) => true,
            (Some(_), Some(second)) => !command.in_range.get() || self.matches(second),
        }
    }

    /// Replace in the pattern space what the command's expression matches, writing it
    /// if the flag `p` asks and a replacement was made.
    fn replace(&mut self, replace: &Replace) {
        let global = replace.global || self.script.options.global;
        let replaced = if global {
            self.replace_all(&replace.regexp, &replace.replacement)
        } else {
            self.replace_one(&replace.regexp, &replace.replacement)
        };
        if replaced && replace.print {
            self.write_pattern();
        }
    }

    /// Replace every match in the pattern space, saying whether any was replaced.
    fn replace_all(&mut self, regexp: &Regexp, replacement: &[u8]) -> bool {
        let found: Vec<regexp::Match> = regexp.find_all(&self.pattern).collect();
        if found.is_empty() {
            return false;
        }
        let mut out = Vec::new();
        let mut from = 0;
        for found in &found {
            let range = found.range();
            out.extend_from_slice(&self.pattern[from..range.start]);
            let _ = substitute(replacement, found, &self.pattern, &mut out);
            from = range.end;
        }
        out.extend_from_slice(&self.pattern[from..]);
        self.pattern = out;
        true
    }

    /// Replace the first match in the pattern space, saying whether one was replaced.
    fn replace_one(&mut self, regexp: &Regexp, replacement: &[u8]) -> bool {
        let Some(found) = regexp.find(&self.pattern) else { return false };
        let range = found.range();
        let mut out = Vec::new();
        out.extend_from_slice(&self.pattern[..range.start]);
        if substitute(replacement, &found, &self.pattern, &mut out).is_err() {
            return false;
        }
        out.extend_from_slice(&self.pattern[range.end..]);
        self.pattern = out;
        true
    }

    /// Exchange each character of the pattern space that the command lists for the
    /// character at the same place in its second list.
    fn translate(&mut self, translate: &Translate) {
        let mut out = Vec::new();
        let mut bytes = self.pattern.as_slice();
        while !bytes.is_empty() {
            let (rune, len) = decode(bytes);
            let mapped = translate
                .from
                .iter()
                .position(|from| *from == rune)
                .map_or(rune, |place| translate.to[place]);
            encode(mapped, &mut out);
            bytes = &bytes[len..];
        }
        self.pattern = out;
    }

    /// Write `bytes` and a newline to the output.
    fn write(&mut self, bytes: &[u8]) {
        self.output.write(bytes);
        self.output.write(b"\n");
    }

    /// Write the pattern space and a newline to the output.  It borrows the output and
    /// the pattern space apart, that the call may take both.
    fn write_pattern(&mut self) {
        self.output.write(&self.pattern);
        self.output.write(b"\n");
    }

    /// Write what `a\\` set aside, after this cycle's output and before the next line
    /// is read.
    fn write_pending(&mut self) {
        if !self.pending.is_empty() {
            let pending = core::mem::take(&mut self.pending);
            self.output.write(&pending);
        }
    }
}

/// The character that is byte 0, when that is no part of a rune, numbered above every
/// rune, as the [`regexp`] crate numbers the broken bytes of its texts.
const BROKEN: u32 = char::MAX as u32 + 1;

/// The first character of `bytes` and its length: a rune, or a byte that begins none,
/// which is numbered above them.
fn decode(bytes: &[u8]) -> (u32, usize) {
    let first = bytes[0];
    let len = match first {
        0x00..=0x7f => return (u32::from(first), 1),
        0x80..=0xdf => 2,
        0xe0..=0xef => 3,
        _ => 4,
    };
    let rune = bytes
        .get(..len)
        .and_then(|bytes| core::str::from_utf8(bytes).ok())
        .and_then(|text| text.chars().next());
    match rune {
        Some(rune) => (u32::from(rune), len),
        None => (BROKEN + u32::from(first), 1),
    }
}

/// Add the UTF-8 of `rune`, which is one broken byte when it is above every rune, to
/// `out`.
fn encode(rune: u32, out: &mut Vec<u8>) {
    if let Some(text) = char::from_u32(rune) {
        let mut buffer = [0; 4];
        out.extend_from_slice(text.encode_utf8(&mut buffer).as_bytes());
    } else {
        out.push((rune - BROKEN) as u8);
    }
}

/// The reading of a script: line by line, command by command, the blocks keeping their
/// own commands on a stack.
struct Parser<'a> {
    text: &'a [u8],
    pos: usize,
    line: usize,
    last: Option<Vec<u8>>,
    stack: Vec<Vec<Command>>,
}

impl Parser<'_> {
    fn new<'a>(text: &'a [u8]) -> Parser<'a> {
        Parser { text, pos: 0, line: 1, last: None, stack: vec![Vec::new()] }
    }

    /// Every command of the script.
    fn parse(mut self) -> Result<Vec<Command>, Error> {
        while self.pos < self.text.len() {
            self.skip_blanks();
            match self.peek() {
                None => break,
                Some(b'\n') => {
                    self.pos += 1;
                    self.line += 1;
                }
                Some(b'#') => self.skip_to_end_of_line(),
                Some(b';') => {
                    self.pos += 1;
                }
                Some(b'}') => return Err(self.error("unmatched }")),
                Some(_) => self.command()?,
            }
        }
        if self.stack.len() > 1 {
            return Err(self.error("unmatched {"));
        }
        Ok(self.stack.pop().unwrap_or_default())
    }

    /// One command: its addresses, its `!`, and its function with its argument.
    fn command(&mut self) -> Result<(), Error> {
        let first = self.address()?;
        let second = match self.peek() {
            Some(b',') => {
                self.pos += 1;
                Some(self.address_no_blank()?)
            }
            _ => None,
        };
        self.skip_blanks();
        let negated = match self.peek() {
            Some(b'!') => {
                self.pos += 1;
                true
            }
            _ => false,
        };
        let byte = match self.peek() {
            Some(byte) if byte != b'\n' && byte != b'\r' => byte,
            _ => return Err(self.error("missing function")),
        };
        self.pos += 1;
        let function = self.function(byte, second.is_some())?;
        self.after_function();
        push(
            &mut self.stack,
            Command { first, second, function, negated, in_range: Cell::new(false) },
        );
        Ok(())
    }

    /// The function whose letter `byte` has just been read, where `two` says the
    /// command has two addresses, which only some functions take.
    fn function(&mut self, byte: u8, two: bool) -> Result<Function, Error> {
        match byte {
            b'p' => Ok(Function::Print),
            b'd' => Ok(Function::Delete),
            b'n' => Ok(Function::Next),
            b's' => self.replace(),
            b'y' => self.translate(),
            b'a' | b'i' if two => Err(self.error(format!("extra address for {}", byte as char))),
            b'a' => Ok(Function::Append(self.text_bytes()?)),
            b'i' => Ok(Function::Insert(self.text_bytes()?)),
            b'c' => Ok(Function::Change(self.text_bytes()?)),
            b'q' => self.at_most_one(byte, two, Function::Quit),
            b'=' => self.at_most_one(byte, two, Function::Number),
            b'{' => self.block(),
            b';' => Ok(Function::None),
            b'g' | b'G' | b'h' | b'H' | b'x' | b'N' | b'D' | b'P' | b'b' | b't' | b':' | b'r'
            | b'w' => Err(self.error(format!("not yet: {}", byte as char))),
            _ => Err(self.error(format!("unknown function: {}", byte as char))),
        }
    }

    /// A function that takes at most one address, for when the command has `two`.
    fn at_most_one(&mut self, byte: u8, two: bool, function: Function) -> Result<Function, Error> {
        if two {
            return Err(self.error(format!("extra address for {}", byte as char)));
        }
        Ok(function)
    }

    /// The block from its `{` to its `}`, with the commands between.
    fn block(&mut self) -> Result<Function, Error> {
        self.stack.push(Vec::new());
        let result = self.block_body();
        let commands = self.stack.pop().unwrap_or_default();
        result?;
        Ok(Function::Block(commands))
    }

    /// The commands of a block, up to its `}`.
    fn block_body(&mut self) -> Result<(), Error> {
        loop {
            self.skip_blanks();
            match self.peek() {
                None => return Err(self.error("unmatched {")),
                Some(b'\n') => {
                    self.pos += 1;
                    self.line += 1;
                }
                Some(b'#') => self.skip_to_end_of_line(),
                Some(b';') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some(_) => self.command()?,
            }
        }
    }

    /// `s<del>re<del>repl<del>flags`, where the delimiter is the first character after
    /// the `s`.  The replacement is kept as it is written, for [`regexp::substitute`]
    /// to take its `&` and `\1` to `\9` from.
    fn replace(&mut self) -> Result<Function, Error> {
        let delimiter = match self.peek() {
            Some(byte) if byte != b'\n' => byte,
            _ => return Err(self.error("missing delimiter")),
        };
        let regexp = self.pattern(delimiter)?;
        let replacement = self.field(delimiter, false)?;
        let mut global = false;
        let mut print = false;
        loop {
            match self.peek() {
                Some(b'g') => {
                    self.pos += 1;
                    global = true;
                }
                Some(b'p') => {
                    self.pos += 1;
                    print = true;
                }
                Some(b'w') => {
                    self.pos += 1;
                    return Err(self.error("not yet: w"));
                }
                Some(byte) if byte.is_ascii_digit() => {
                    return Err(self.error(format!("unknown flag: {}", byte as char)));
                }
                Some(b'\n') | Some(b';') | Some(b'#') | None => break,
                Some(_) => return Err(self.error("missing delimiter")),
            }
        }
        Ok(Function::Replace(Box::new(Replace { regexp, replacement, global, print })))
    }

    /// `y<del>from<del>to<del>`, by characters, where `\\` before the delimiter or
    /// before `\\` is that character, `\\n` is a newline, and the two lists are of
    /// equal length.
    fn translate(&mut self) -> Result<Function, Error> {
        let delimiter = match self.peek() {
            Some(byte) if byte != b'\n' => byte,
            _ => return Err(self.error("missing delimiter")),
        };
        self.pos += 1;
        let from = self.field(delimiter, true)?;
        let to = self.field(delimiter, true)?;
        let from = runes(&from);
        let to = runes(&to);
        if from.len() != to.len() {
            return Err(self.error("y: lists of unequal length"));
        }
        Ok(Function::Translate(Translate { from, to }))
    }

    /// The text of `a\\`, `i\\` and `c\\`: the lines after the command, all but the
    /// last ending in `\\`, joined, with each `\\` that ends a line taken out.
    fn text_bytes(&mut self) -> Result<Vec<u8>, Error> {
        if self.peek() == Some(b'\\') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'\n') => self.pos += 1,
            _ => return Err(self.error("missing newline after a\\, i\\ or c\\")),
        }
        let mut out = Vec::new();
        loop {
            let start = self.pos;
            while !matches!(self.peek(), None | Some(b'\n')) {
                self.pos += 1;
            }
            let end = self.pos;
            let rest = &self.text[start..end];
            if rest.last() == Some(&b'\\') {
                unescape(&rest[..rest.len() - 1], &mut out, false)?;
                out.push(b'\n');
                self.line += 1;
                match self.peek() {
                    Some(b'\n') => self.pos += 1,
                    _ => return Err(self.error("unterminated text")),
                }
            } else {
                unescape(rest, &mut out, false)?;
                if end < self.text.len() {
                    self.pos += 1;
                    self.line += 1;
                }
                return Ok(out);
            }
        }
    }

    /// The expression between two `delimiter`s: the first `delimiter` with no `\\`
    /// before it closes it and the bytes before it go to [`regexp`] as they are, for
    /// [`regexp`] takes the `\\` before any character as making that character literal,
    /// and an empty expression is the last one used.
    fn pattern(&mut self, delimiter: u8) -> Result<Regexp, Error> {
        let start = self.pos + 1;
        let end = self.scan(delimiter, start)?;
        let whole = &self.text[start..end];
        let expression: Vec<u8> = if whole.is_empty() {
            match &self.last {
                Some(last) => last.clone(),
                None => return Err(self.error("missing expression")),
            }
        } else {
            whole.to_vec()
        };
        self.last = Some(expression.clone());
        self.pos = end + 1;
        Regexp::new(&expression).map_err(|err| self.error(err.as_str()))
    }

    /// The bytes between two `delimiter`s, where the field starts at `start`.  With
    /// `escape`, each `\\` is taken out and `\\n` is a newline; without it, the bytes
    /// are kept as they are written.
    fn field(&mut self, delimiter: u8, escape: bool) -> Result<Vec<u8>, Error> {
        let start = self.pos;
        let end = self.scan(delimiter, start)?;
        let whole = &self.text[start..end];
        let mut field = Vec::new();
        if escape {
            unescape(whole, &mut field, true)?;
        } else {
            field.extend_from_slice(whole);
        }
        self.pos = end + 1;
        Ok(field)
    }

    /// The offset of the `delimiter` that closes the field starting at `start`, where
    /// `\\` before any character stands for that character and so is skipped over.
    fn scan(&self, delimiter: u8, start: usize) -> Result<usize, Error> {
        let mut end = start;
        while end < self.text.len() && self.text[end] != b'\n' {
            match self.text[end] {
                b'\\' => end += 2,
                byte if byte == delimiter => break,
                _ => end += 1,
            }
        }
        if end >= self.text.len() || self.text[end] != delimiter {
            return Err(self.error("missing delimiter"));
        }
        Ok(end)
    }

    /// What comes after a function: a comment ends the line.
    fn after_function(&mut self) {
        self.skip_blanks();
        if self.peek() == Some(b'#') {
            self.skip_to_end_of_line();
        }
    }

    /// The address before any blank: a number, `$`, or `/re/`.
    fn address_no_blank(&mut self) -> Result<Address, Error> {
        match self.peek() {
            Some(byte) if byte.is_ascii_digit() => {
                let mut number = 0usize;
                while let Some(byte) = self.peek_digit() {
                    number = number.saturating_mul(10).saturating_add(usize::from(byte - b'0'));
                    self.pos += 1;
                }
                Ok(Address::Number(number))
            }
            Some(b'$') => {
                self.pos += 1;
                Ok(Address::Last)
            }
            Some(b'/') => self.pattern(b'/').map(|regexp| Address::Pattern(Box::new(regexp))),
            _ => Err(self.error("missing address")),
        }
    }

    /// The address, where blanks before it are skipped and none given is `None`.  An
    /// address is a number, `$`, or `/re/`; any other character begins the function.
    fn address(&mut self) -> Result<Option<Address>, Error> {
        self.skip_blanks();
        match self.peek() {
            Some(byte) if byte.is_ascii_digit() || byte == b'$' || byte == b'/' => {
                Ok(Some(self.address_no_blank()?))
            }
            _ => Ok(None),
        }
    }

    fn peek(&self) -> Option<u8> {
        self.text.get(self.pos).copied()
    }

    fn peek_digit(&self) -> Option<u8> {
        match self.peek() {
            Some(byte) if byte.is_ascii_digit() => Some(byte),
            _ => None,
        }
    }

    fn skip_blanks(&mut self) {
        while matches!(self.peek(), Some(b' ') | Some(b'\t')) {
            self.pos += 1;
        }
    }

    fn skip_to_end_of_line(&mut self) {
        while !matches!(self.peek(), None | Some(b'\n')) {
            self.pos += 1;
        }
    }

    fn error(&self, message: impl Into<String>) -> Error {
        Error { line: self.line, message: message.into() }
    }
}

/// Add `command` to the commands of the block on the top of the stack.
fn push(stack: &mut [Vec<Command>], command: Command) {
    if let Some(commands) = stack.last_mut() {
        commands.push(command);
    }
}

/// The characters of `bytes`, each a rune.
fn runes(bytes: &[u8]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut bytes = bytes;
    while !bytes.is_empty() {
        let (rune, len) = decode(bytes);
        out.push(rune);
        bytes = &bytes[len..];
    }
    out
}

/// Add `bytes` to `out`, taking out each `\\` that is before another character and
/// making that character literal, `\\n` a newline only where `newline`.
fn unescape(bytes: &[u8], out: &mut Vec<u8>, newline: bool) -> Result<(), Error> {
    let mut bytes = bytes;
    while !bytes.is_empty() {
        match bytes[0] {
            b'\\' => {
                let (next, rest) = bytes
                    .split_at_checked(2)
                    .ok_or_else(|| Error { line: 0, message: String::from("trailing \\") })?;
                match next[1] {
                    b'n' if newline => out.push(b'\n'),
                    byte => out.push(byte),
                }
                bytes = rest;
            }
            byte => {
                out.push(byte);
                bytes = &bytes[1..];
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    /// The input lines, without their newlines.
    struct Input<'a> {
        lines: &'a [&'a [u8]],
        pos: usize,
    }

    impl<'a> Lines for Input<'a> {
        fn next_line(&mut self) -> Result<Option<&[u8]>, Error> {
            match self.lines.get(self.pos) {
                Some(&line) => {
                    self.pos += 1;
                    Ok(Some(line))
                }
                None => Ok(None),
            }
        }

        fn is_last(&self) -> bool {
            self.pos == self.lines.len()
        }
    }

    /// The output collected.
    #[derive(Default)]
    struct Output(Vec<u8>);

    impl Sink for Output {
        fn write(&mut self, bytes: &[u8]) {
            self.0.extend_from_slice(bytes);
        }
    }

    /// Run `script` with `options` over `lines`, returning what was written, or the
    /// error as a string.
    fn run(script: &str, options: Options, lines: &[&[u8]]) -> Result<Vec<u8>, String> {
        let script = Script::parse(script.as_bytes(), options).map_err(|err| err.to_string())?;
        let mut input = Input { lines, pos: 0 };
        let mut output = Output::default();
        script.run(&mut input, &mut output).map_err(|err| err.to_string())?;
        Ok(output.0)
    }

    /// The lines joined with newlines, for a message.
    fn show(lines: &[&[u8]]) -> String {
        let mut out = String::new();
        for (i, line) in lines.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            out.push_str(&String::from_utf8_lossy(line));
        }
        out
    }

    /// Check the rows of script, options, input and expected output, gathering every
    /// mismatch.
    #[track_caller]
    fn check(rows: &[(&str, Options, &[&[u8]], &[u8])]) {
        let mut wrong = String::new();
        for (script, options, lines, expected) in rows {
            match run(script, *options, lines) {
                Ok(got) if got == *expected => {}
                Ok(got) => {
                    wrong += &format!(
                        "{script:?} on {:?}: {:?}, not {:?}\n",
                        show(lines),
                        String::from_utf8_lossy(&got),
                        String::from_utf8_lossy(expected)
                    )
                }
                Err(err) => wrong += &format!("{script:?}: {err}\n"),
            }
        }
        assert!(wrong.is_empty(), "\n{wrong}");
    }

    /// Check that `script` fails to parse with `message`.
    #[track_caller]
    fn check_error(script: &str, message: &str) {
        match Script::parse(script.as_bytes(), Options::default()) {
            Err(err) if err.message() == message => {}
            Err(err) => panic!("{script:?}: {}, not {message}", err.message()),
            Ok(_) => panic!("{script:?}: parsed, not {message:?}"),
        }
    }

    const PLAIN: Options = Options { quiet: false, global: false };
    const QUIET: Options = Options { quiet: true, global: false };
    const GLOBAL: Options = Options { quiet: false, global: true };

    #[test]
    fn default_output() {
        check(&[
            ("", PLAIN, &[b"a".as_slice()], b"a\n"),
            ("", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\nb\n"),
            ("d", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b""),
            ("1d", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"b\n"),
            ("p", QUIET, &[b"a".as_slice()], b"a\n"),
            ("", PLAIN, &[b"".as_slice()], b"\n"),
        ]);
    }

    #[test]
    fn print_command() {
        check(&[
            ("p", PLAIN, &[b"a".as_slice()], b"a\na\n"),
            ("/a/p", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\na\nb\n"),
            ("2p", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\nb\nb\n"),
            ("$p", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\nb\nb\n"),
            ("/a/p", QUIET, &[b"a".as_slice(), b"b".as_slice()], b"a\n"),
        ]);
    }

    #[test]
    fn delete_command() {
        check(&[
            ("/a/d", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"b\n"),
            ("1,2d", PLAIN, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"c\n"),
            ("$d", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\n"),
        ]);
    }

    #[test]
    fn quit_command() {
        check(&[
            ("q", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\n"),
            ("q", QUIET, &[b"a".as_slice(), b"b".as_slice()], b""),
            ("/b/q", PLAIN, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"a\nb\n"),
            ("2q", PLAIN, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"a\nb\n"),
        ]);
    }

    #[test]
    fn number_command() {
        check(&[
            ("=", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"1\na\n2\nb\n"),
            ("/b/=", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\n2\nb\n"),
            ("=", QUIET, &[b"a".as_slice()], b"1\n"),
        ]);
    }

    #[test]
    fn next_command() {
        check(&[
            ("n", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\nb\n"),
            ("n", PLAIN, &[b"a".as_slice()], b"a\n"),
            ("n", QUIET, &[b"a".as_slice(), b"b".as_slice()], b""),
            ("n", PLAIN, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"a\nb\nc\n"),
        ]);
    }

    #[test]
    fn substitute_command() {
        check(&[
            ("s/a/b/", PLAIN, &[b"a".as_slice()], b"b\n"),
            ("s/a/b/g", PLAIN, &[b"aaa".as_slice()], b"bbb\n"),
            ("s/^a/b/", PLAIN, &[b"a".as_slice()], b"b\n"),
            ("s/a/b/p", QUIET, &[b"a".as_slice(), b"c".as_slice()], b"b\n"),
            ("s/a/b/g", GLOBAL, &[b"aaa".as_slice()], b"bbb\n"),
            ("s/a/b/", GLOBAL, &[b"aa".as_slice()], b"bb\n"),
            ("s/a/b/", PLAIN, &[b"aa".as_slice()], b"ba\n"),
            ("s/(a)(b)/\\2\\1/", PLAIN, &[b"ab".as_slice()], b"ba\n"),
            ("s/a/x&y/", PLAIN, &[b"a".as_slice()], b"xay\n"),
            ("s/&/x/", PLAIN, &[b"&".as_slice()], b"x\n"),
            ("s/a/b/", PLAIN, &[b"c".as_slice()], b"c\n"),
            ("s|x|y|", PLAIN, &[b"x".as_slice()], b"y\n"),
            ("s#x#y#", PLAIN, &[b"x".as_slice()], b"y\n"),
            ("s/a/b/gp", QUIET, &[b"a".as_slice()], b"b\n"),
        ]);
    }

    #[test]
    fn translate_command() {
        check(&[
            ("y/ab/AB/", PLAIN, &[b"ab".as_slice()], b"AB\n"),
            ("y/abc/xyz/", PLAIN, &[b"cba".as_slice()], b"zyx\n"),
            ("y/a/A/", PLAIN, &[b"aA".as_slice()], b"AA\n"),
            ("y|a|A|", PLAIN, &[b"a".as_slice()], b"A\n"),
        ]);
    }

    #[test]
    fn append_command() {
        check(&[
            ("a\\\nx", PLAIN, &[b"a".as_slice()], b"a\nx\n"),
            ("1a\\\nx", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\nx\nb\n"),
            ("a\\\nx\\\ny", PLAIN, &[b"a".as_slice()], b"a\nx\ny\n"),
            ("a\\\nx", QUIET, &[b"a".as_slice()], b"x\n"),
        ]);
    }

    #[test]
    fn insert_command() {
        check(&[
            ("i\\\nx", PLAIN, &[b"a".as_slice()], b"x\na\n"),
            ("1i\\\nx", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"x\na\nb\n"),
            ("i\\\nx", QUIET, &[b"a".as_slice()], b"x\n"),
        ]);
    }

    #[test]
    fn change_command() {
        check(&[
            ("c\\\nx", PLAIN, &[b"a".as_slice()], b"x\n"),
            ("1c\\\nx", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"x\nb\n"),
            ("/a/c\\\nx", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"x\nb\n"),
            ("c\\\nx", QUIET, &[b"a".as_slice()], b"x\n"),
        ]);
    }

    #[test]
    fn change_range() {
        check(&[
            ("/a/,/b/c\\\nx", PLAIN, &[b"a".as_slice(), b"m".as_slice(), b"b".as_slice()], b"x\n"),
            (
                "1,3c\\\nx",
                PLAIN,
                &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice(), b"d".as_slice()],
                b"x\nd\n",
            ),
        ]);
    }

    #[test]
    fn negation() {
        check(&[
            ("/a/!p", QUIET, &[b"a".as_slice(), b"b".as_slice()], b"b\n"),
            ("1!d", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\n"),
            ("/a/!d", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\n"),
        ]);
    }

    #[test]
    fn blocks() {
        check(&[
            ("/a/{p;p}", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\na\na\nb\n"),
            ("1{d}", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"b\n"),
            ("/a/{/b/p}", PLAIN, &[b"a".as_slice()], b"a\n"),
            ("{p;p}", QUIET, &[b"a".as_slice()], b"a\na\n"),
        ]);
    }

    #[test]
    fn semicolons() {
        check(&[
            ("p;p", PLAIN, &[b"a".as_slice()], b"a\na\na\n"),
            ("1p;2p", PLAIN, &[b"a".as_slice(), b"b".as_slice()], b"a\na\nb\nb\n"),
            ("p;", PLAIN, &[b"a".as_slice()], b"a\na\n"),
        ]);
    }

    #[test]
    fn comments() {
        check(&[
            ("# comment\np", PLAIN, &[b"a".as_slice()], b"a\na\n"),
            ("p # comment", PLAIN, &[b"a".as_slice()], b"a\na\n"),
            ("# only a comment", PLAIN, &[b"a".as_slice()], b"a\n"),
        ]);
    }

    #[test]
    fn addresses() {
        check(&[
            ("1,2p", QUIET, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"a\nb\n"),
            ("/a/,/b/p", QUIET, &[b"a".as_slice(), b"x".as_slice(), b"b".as_slice()], b"a\nx\nb\n"),
            ("1,/b/p", QUIET, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"a\nb\n"),
            ("1,1p", QUIET, &[b"a".as_slice(), b"b".as_slice()], b"a\n"),
            ("2,1p", QUIET, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"b\n"),
            ("2,2p", QUIET, &[b"a".as_slice(), b"b".as_slice(), b"c".as_slice()], b"b\n"),
            ("$p", QUIET, &[b"a".as_slice(), b"b".as_slice()], b"b\n"),
            ("/a/,/a/p", QUIET, &[b"a".as_slice(), b"x".as_slice(), b"a".as_slice()], b"a\nx\na\n"),
            ("/a/,/b/p", QUIET, &[b"a".as_slice(), b"x".as_slice()], b"a\nx\n"),
            (
                "/a/,/b/p",
                QUIET,
                &[
                    b"a".as_slice(),
                    b"x".as_slice(),
                    b"b".as_slice(),
                    b"a".as_slice(),
                    b"b".as_slice(),
                ],
                b"a\nx\nb\na\nb\n",
            ),
        ]);
    }

    #[test]
    fn empty_reuses_last() {
        check(&[
            ("s/a/b/\ns//c/", PLAIN, &[b"aba".as_slice()], b"bbc\n"),
            ("/a/p\n//p", PLAIN, &[b"a".as_slice()], b"a\na\na\n"),
        ]);
    }

    #[test]
    fn escaped_delimiter() {
        check(&[
            (r"s/a\/b/c/", PLAIN, &[b"a/b".as_slice()], b"c\n"),
            (r"/\//p", QUIET, &[b"/".as_slice()], b"/\n"),
        ]);
    }

    #[test]
    fn backslashes_in_expression() {
        check(&[
            (r"s/\\/x/", PLAIN, &[b"\\".as_slice()], b"x\n"),
            (r"s/\\x/x/", PLAIN, &[b"\\x".as_slice(), b"x".as_slice()], b"x\nx\n"),
            (r"s/\./x/", PLAIN, &[b"a.b".as_slice()], b"axb\n"),
            (r"s/\./x/", PLAIN, &[b"axb".as_slice()], b"axb\n"),
            (r"/a\nb/p", QUIET, &[b"a\nb".as_slice()], b"a\nb\n"),
            (r"s/\n/x/", PLAIN, &[b"a\nb".as_slice()], b"axb\n"),
        ]);
    }

    #[test]
    fn backslashes_in_text() {
        check(&[
            ("a\\\nx\\ny", PLAIN, &[b"z".as_slice()], b"z\nxny\n"),
            ("i\\\nx\\ny", PLAIN, &[b"z".as_slice()], b"xny\nz\n"),
            ("c\\\nx\\ny", PLAIN, &[b"z".as_slice()], b"xny\n"),
            ("a\\\nx\\\ny", PLAIN, &[b"z".as_slice()], b"z\nx\ny\n"),
            ("a\\\nx\\\\y", PLAIN, &[b"z".as_slice()], b"z\nx\\y\n"),
        ]);
    }

    #[test]
    fn parse_errors() {
        check_error("z", "unknown function: z");
        check_error("1,p", "missing address");
        check_error("1,2q", "extra address for q");
        check_error("1,2=", "extra address for =");
        check_error("1,2a", "extra address for a");
        check_error("1,2i", "extra address for i");
        check_error("{", "unmatched {");
        check_error("}", "unmatched }");
        check_error("s/a/b", "missing delimiter");
        check_error("s/a", "missing delimiter");
        check_error("y/ab/x/", "y: lists of unequal length");
        check_error("a x", "missing newline after a\\, i\\ or c\\");
        check_error("a\\\nx\\", "unterminated text");
        check_error("s/(a/b/", "unmatched (");
        check_error("s//x/", "missing expression");
        check_error("g", "not yet: g");
        check_error("N", "not yet: N");
        check_error("s/a/b/1", "unknown flag: 1");
        check_error("s/a/b/w", "not yet: w");
        check_error("1,2", "missing function");
    }
}
