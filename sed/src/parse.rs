//! Reading a script.

use alloc::{format, rc::Rc, string::String, vec::Vec};

use regexp::Regexp;

use crate::{Address, Addresses, Command, Error, Function, Options, Script, Substitution, rune};

/// The most bytes in a label.
const MAX_LABEL: usize = 64;

/// The most files a script writes.
const MAX_FILES: usize = 120;

/// Read the script `text`.
pub fn script(text: &[u8], options: Options) -> Result<Script, Error> {
    let mut parser = Parser {
        text,
        at: 0,
        start: 0,
        is_global: options.global,
        commands: Vec::new(),
        files: Vec::new(),
        blocks: Vec::new(),
        labels: Vec::new(),
        branches: Vec::new(),
        regexp: None,
    };
    parser.script()?;
    Ok(Script { commands: parser.commands, files: parser.files, is_quiet: options.quiet })
}

struct Parser<'a> {
    text: &'a [u8],
    at: usize,
    /// Where the command being read starts.
    start: usize,
    is_global: bool,
    commands: Vec<Command>,
    /// The names of the files to write.
    files: Vec<String>,
    /// The index of each open `{`, and where its command starts.
    blocks: Vec<(usize, usize)>,
    /// Each label, and the index of the command after it.
    labels: Vec<(&'a [u8], usize)>,
    branches: Vec<Branch<'a>>,
    /// The last expression.
    regexp: Option<Rc<Regexp>>,
}

/// A `b` or `t` whose label is yet to be found.
struct Branch<'a> {
    label: &'a [u8],
    /// The index of the command.
    index: usize,
    /// Where the command starts.
    start: usize,
}

impl<'a> Parser<'a> {
    fn script(&mut self) -> Result<(), Error> {
        loop {
            self.skip_blanks();
            match self.peek() {
                None => break,
                Some(b'\n' | b';') => self.at += 1,
                Some(b'#') => {
                    self.rest_until(b"\n");
                }
                Some(_) => self.command()?,
            }
        }
        if let Some((_, start)) = self.blocks.pop() {
            self.start = start;
            return Err(self.error("unmatched {"));
        }
        self.resolve_branches()
    }

    fn command(&mut self) -> Result<(), Error> {
        self.start = self.at;
        let addresses = self.addresses()?;
        let is_negated = self.skip(b'!');
        self.skip_blanks();
        let letter = match self.peek() {
            None | Some(b'\n' | b';' | b'#') => return Err(self.error("missing function")),
            Some(letter) => letter,
        };
        let count = match addresses {
            Addresses::All => 0,
            Addresses::One(_) => 1,
            Addresses::Range(..) => 2,
        };
        if count > max_addresses(letter) {
            return Err(self.error(format!("extra address for {}", char::from(letter))));
        }
        if let b'}' | b':' = letter {
            if is_negated {
                return Err(self.error("missing function"));
            }
            self.at += 1;
            if letter == b':' {
                return self.label();
            }
            self.close_block()?;
            return self.end(letter);
        }
        let function = self.function(letter)?;
        self.commands.push(Command { addresses, is_negated, function });
        Ok(())
    }

    /// Read the function `letter`, its argument, and the end of the command.
    fn function(&mut self, letter: u8) -> Result<Function, Error> {
        let start = self.at;
        self.at += 1;
        let function = match letter {
            b'{' => {
                self.blocks.push((self.commands.len(), self.start));
                return Ok(Function::Block(0));
            }
            b'a' => return self.lines(letter).map(Function::Append),
            b'c' => return self.lines(letter).map(Function::Change),
            b'i' => return self.lines(letter).map(Function::Insert),
            b'b' => return Ok(Function::Branch(self.branch())),
            b't' => return Ok(Function::BranchIfSubstituted(self.branch())),
            b'r' => return self.file_name(letter).map(Function::ReadFile),
            b'w' => return self.written_file().map(Function::WriteFile),
            b'=' => Function::Number,
            b'd' => Function::Delete,
            b'D' => Function::DeleteLine,
            b'g' => Function::GetHold,
            b'G' => Function::GetHoldAfter,
            b'h' => Function::Hold,
            b'H' => Function::HoldAfter,
            b'x' => Function::Exchange,
            b'N' => Function::NextAfter,
            b'P' => Function::PrintLine,
            b'n' => Function::Next,
            b'p' => Function::Print,
            b'q' => Function::Quit,
            b's' => self.substitution()?,
            b'y' => self.transliteration()?,
            _ => return Err(self.unknown("function", start)),
        };
        self.end(letter)?;
        Ok(function)
    }

    /// Have the last `{` skip to here.
    fn close_block(&mut self) -> Result<(), Error> {
        let Some((open, _)) = self.blocks.pop() else {
            return Err(self.error("unmatched }"));
        };
        self.commands[open].function = Function::Block(self.commands.len());
        Ok(())
    }

    /// The text up to the end of a label, without the blanks around it.
    fn label_name(&mut self) -> &'a [u8] {
        self.rest_until(b"\n;}").trim_ascii()
    }

    fn label(&mut self) -> Result<(), Error> {
        let label = self.label_name();
        if label.is_empty() {
            return Err(self.error("missing label"));
        }
        if label.len() > MAX_LABEL {
            return Err(self.error("label too long"));
        }
        if self.labels.iter().any(|other| other.0 == label) {
            return Err(self.wrong_label("duplicate", label));
        }
        self.labels.push((label, self.commands.len()));
        Ok(())
    }

    /// Read the label of the next command, and return where that goes to until the
    /// label is found.
    fn branch(&mut self) -> usize {
        let label = self.label_name();
        self.branches.push(Branch { label, index: self.commands.len(), start: self.start });
        0
    }

    /// Have each branch go to its label, or without one to the end of the script.
    fn resolve_branches(&mut self) -> Result<(), Error> {
        for Branch { label, index, start } in core::mem::take(&mut self.branches) {
            let place = self.labels.iter().find(|other| other.0 == label);
            let end = label.is_empty().then_some(self.commands.len());
            let Some(place) = place.map(|place| place.1).or(end) else {
                self.start = start;
                return Err(self.wrong_label("undefined", label));
            };
            if let Function::Branch(to) | Function::BranchIfSubstituted(to) =
                &mut self.commands[index].function
            {
                *to = place;
            }
        }
        Ok(())
    }

    fn wrong_label(&self, what: &str, label: &[u8]) -> Error {
        self.error(format!("{what} label: {}", String::from_utf8_lossy(label)))
    }

    /// The name of a file after exactly one blank: all the rest of the line.
    fn file_name(&mut self, letter: u8) -> Result<String, Error> {
        let has_blank = self.skip(b' ') || self.skip(b'\t');
        let name = self.rest_until(b"\n");
        if !has_blank || name.is_empty() {
            let letter = char::from(letter);
            return Err(self.error(format!("missing blank and file name after {letter}")));
        }
        let name = core::str::from_utf8(name).map_err(|_| self.error("file name is not UTF-8"))?;
        Ok(name.into())
    }

    /// The index of the file whose name comes after a `w`.
    fn written_file(&mut self) -> Result<usize, Error> {
        let name = self.file_name(b'w')?;
        if let Some(file) = self.files.iter().position(|other| *other == name) {
            return Ok(file);
        }
        if self.files.len() == MAX_FILES {
            return Err(self.error("too many files"));
        }
        self.files.push(name);
        Ok(self.files.len() - 1)
    }

    /// Expect no more of the command with the function `letter`.
    fn end(&mut self, letter: u8) -> Result<(), Error> {
        self.skip_blanks();
        match self.peek() {
            None | Some(b'\n' | b';' | b'#' | b'}') => Ok(()),
            Some(_) => Err(self.error(format!("extra text after {}", char::from(letter)))),
        }
    }

    fn addresses(&mut self) -> Result<Addresses, Error> {
        let first = self.address()?;
        self.skip_blanks();
        let has_second = self.skip(b',');
        self.skip_blanks();
        let second = if has_second { self.address()? } else { None };
        self.skip_blanks();
        match (first, second) {
            (Some(first), Some(second)) => Ok(Addresses::Range(first, second)),
            _ if has_second => Err(self.error("missing address")),
            (Some(first), None) => Ok(Addresses::One(first)),
            _ => Ok(Addresses::All),
        }
    }

    fn address(&mut self) -> Result<Option<Address>, Error> {
        let address = match self.peek() {
            Some(b'0'..=b'9') => Address::Number(self.number()),
            Some(b'$') => {
                self.at += 1;
                Address::Last
            }
            Some(b'/') => Address::Match(self.regexp()?),
            Some(b'\\') => {
                self.at += 1;
                Address::Match(self.regexp()?)
            }
            _ => return Ok(None),
        };
        Ok(Some(address))
    }

    /// A number, or the greatest there is when it is beyond that.
    fn number(&mut self) -> usize {
        let mut number = 0_usize;
        while let Some(digit @ b'0'..=b'9') = self.peek() {
            number = number.saturating_mul(10).saturating_add(usize::from(digit - b'0'));
            self.at += 1;
        }
        number
    }

    /// A delimiter, an expression, and the delimiter again.
    fn regexp(&mut self) -> Result<Rc<Regexp>, Error> {
        let delimiter = self.delimiter()?;
        self.regexp_to(delimiter)
    }

    fn regexp_to(&mut self, delimiter: &[u8]) -> Result<Rc<Regexp>, Error> {
        let pattern = self.field(delimiter)?;
        if !pattern.is_empty() {
            let regexp = Regexp::new(pattern).map_err(|err| self.error(err.as_str()))?;
            self.regexp = Some(Rc::new(regexp));
        }
        self.regexp.clone().ok_or_else(|| self.error("missing expression"))
    }

    fn substitution(&mut self) -> Result<Function, Error> {
        let delimiter = self.delimiter()?;
        let mut substitution = Substitution {
            regexp: self.regexp_to(delimiter)?,
            replacement: self.field(delimiter)?,
            is_global: self.is_global,
            is_printed: false,
            file: None,
        };
        loop {
            match self.peek() {
                Some(b'g') => substitution.is_global = true,
                Some(b'p') => substitution.is_printed = true,
                Some(b'w') => {
                    self.at += 1;
                    substitution.file = Some(self.written_file()?);
                    break;
                }
                None | Some(b' ' | b'\t' | b'\n' | b';' | b'#' | b'}') => break,
                Some(_) => return Err(self.unknown("flag", self.at)),
            }
            self.at += 1;
        }
        Ok(Function::Substitute(substitution))
    }

    fn transliteration(&mut self) -> Result<Function, Error> {
        let delimiter = self.delimiter()?;
        let from = unescape(&self.field(delimiter)?);
        let to = unescape(&self.field(delimiter)?);
        if from.len() != to.len() {
            return Err(self.error("lists of unequal length"));
        }
        Ok(Function::Transliterate(from.into_iter().zip(to).collect()))
    }

    fn delimiter(&mut self) -> Result<&'a [u8], Error> {
        match self.character() {
            [] | b"\n" | b"\\" => Err(self.error("missing delimiter")),
            delimiter => {
                self.at += delimiter.len();
                Ok(delimiter)
            }
        }
    }

    /// The text up to the next `delimiter`, which is passed over too.  A `\` and the
    /// character after it stay as they are, but for a letter or digit that is the
    /// delimiter: that loses its `\`, with which it could mean something else.
    fn field(&mut self, delimiter: &[u8]) -> Result<Vec<u8>, Error> {
        let mut field = Vec::new();
        loop {
            let character = self.character();
            self.at += character.len();
            match character {
                [] | b"\n" => return Err(self.error("missing delimiter")),
                _ if character == delimiter => return Ok(field),
                b"\\" => {
                    let escaped = self.character();
                    self.at += escaped.len();
                    if escaped != delimiter || !delimiter[0].is_ascii_alphanumeric() {
                        field.push(b'\\');
                    }
                    field.extend_from_slice(escaped);
                }
                _ => field.extend_from_slice(character),
            }
        }
    }

    /// The text of the function `letter`, with the newline of its last line.
    fn lines(&mut self, letter: u8) -> Result<Vec<u8>, Error> {
        match &self.text[self.at..] {
            [b'\\', b'\n', ..] => self.at += 2,
            [b'\\'] => return Err(self.error("unterminated text")),
            _ => {
                let letter = char::from(letter);
                return Err(self.error(format!("missing \\ and newline after {letter}")));
            }
        }
        self.skip_blanks();
        let mut lines = Vec::new();
        loop {
            let byte = match self.next() {
                None | Some(b'\n') => break,
                Some(b'\\') => self.next().ok_or_else(|| self.error("unterminated text"))?,
                Some(byte) => byte,
            };
            lines.push(byte);
            if byte == b'\n' {
                self.skip_blanks();
            }
        }
        lines.push(b'\n');
        Ok(lines)
    }

    fn skip_blanks(&mut self) {
        while let Some(b' ' | b'\t') = self.peek() {
            self.at += 1;
        }
    }

    /// The text up to one of the bytes `ends` or the end of the script.
    fn rest_until(&mut self, ends: &[u8]) -> &'a [u8] {
        let rest = &self.text[self.at..];
        let len = rest.iter().position(|byte| ends.contains(byte)).unwrap_or(rest.len());
        self.at += len;
        &rest[..len]
    }

    /// Pass over `byte` if it is next, and say whether it was.
    fn skip(&mut self, byte: u8) -> bool {
        let is_next = self.peek() == Some(byte);
        self.at += usize::from(is_next);
        is_next
    }

    /// The next byte, which is passed over.
    fn next(&mut self) -> Option<u8> {
        let byte = self.peek()?;
        self.at += 1;
        Some(byte)
    }

    fn peek(&self) -> Option<u8> {
        self.text.get(self.at).copied()
    }

    /// The bytes of the next character, or none at the end.
    fn character(&self) -> &'a [u8] {
        self.character_at(self.at)
    }

    fn character_at(&self, at: usize) -> &'a [u8] {
        let rest = &self.text[at..];
        &rest[..rune::decode(rest).map_or(0, |(_, len)| len)]
    }

    /// The error that the character at `at` is no `what`.
    fn unknown(&self, what: &str, at: usize) -> Error {
        self.error(format!("unknown {what}: {}", String::from_utf8_lossy(self.character_at(at))))
    }

    fn error(&self, message: impl Into<String>) -> Error {
        let newlines = self.text[..self.start].iter().filter(|&&byte| byte == b'\n').count();
        Error { line: Some(newlines + 1), message: message.into() }
    }
}

/// The most addresses the function `letter` takes.
fn max_addresses(letter: u8) -> usize {
    match letter {
        b':' | b'}' => 0,
        b'=' | b'a' | b'i' | b'q' | b'r' => 1,
        _ => 2,
    }
}

/// The characters of a list of `y`.
fn unescape(list: &[u8]) -> Vec<u32> {
    let mut characters = rune::characters(list);
    let mut unescaped = Vec::new();
    while let Some(mut character) = characters.next() {
        if character == u32::from(b'\\') {
            character = match characters.next() {
                Some(next) if next == u32::from(b'n') => u32::from(b'\n'),
                Some(next) => next,
                None => break,
            };
        }
        unescaped.push(character);
    }
    unescaped
}
