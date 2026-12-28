//! Reading the parts of a command.

use alloc::vec::Vec;

use crate::Error;
use crate::print::Format;

/// What is left to read of a command.
pub struct Cursor<'a> {
    rest: &'a [u8],
}

/// Text that ends at a delimiter, or without one at the end of the command.
pub struct Field {
    pub text: Vec<u8>,
    pub is_closed: bool,
}

impl<'a> Cursor<'a> {
    pub fn new(rest: &'a [u8]) -> Cursor<'a> {
        Cursor { rest }
    }

    pub fn peek(&self) -> Option<u8> {
        self.rest.first().copied()
    }

    /// The next byte, which is passed over.
    pub fn next(&mut self) -> Option<u8> {
        let (&byte, rest) = self.rest.split_first()?;
        self.rest = rest;
        Some(byte)
    }

    /// Pass over `byte` if it is next, and say whether it was.
    pub fn skip(&mut self, byte: u8) -> bool {
        let is_next = self.peek() == Some(byte);
        if is_next {
            self.next();
        }
        is_next
    }

    pub fn skip_blanks(&mut self) {
        self.rest = self.rest.trim_ascii_start();
    }

    /// All that is left.
    pub fn rest(&mut self) -> &'a [u8] {
        core::mem::take(&mut self.rest)
    }

    /// Expect nothing more but blanks.
    pub fn end(&mut self) -> Result<(), Error> {
        self.skip_blanks();
        if self.rest.is_empty() { Ok(()) } else { Err(Error::Command) }
    }

    /// A number if one is next.  One that is too great is the greatest there is.
    pub fn number(&mut self) -> Option<usize> {
        let mut number = None;
        while let Some(digit @ b'0'..=b'9') = self.peek() {
            let tens = number.unwrap_or(0_usize).saturating_mul(10);
            number = Some(tens.saturating_add(usize::from(digit - b'0')));
            self.next();
        }
        number
    }

    /// The letters `p`, `l` and `n` that end a command, if there are any.
    pub fn format(&mut self) -> Result<Option<Format>, Error> {
        let mut format = None;
        while let Some(letter @ (b'p' | b'l' | b'n')) = self.peek() {
            self.next();
            let format = format.get_or_insert(Format::default());
            format.is_listed |= letter == b'l';
            format.is_numbered |= letter == b'n';
        }
        self.end()?;
        Ok(format)
    }

    /// The character that is to end the next field: any but a blank or `\`.
    pub fn delimiter(&mut self) -> Result<&'a [u8], Error> {
        match self.character() {
            [] | [b'\\' | b' ' | b'\t' | b'\n'] => Err(Error::Command),
            delimiter => Ok(delimiter),
        }
    }

    /// The text up to the next `delimiter`, which is passed over too.  A `\` and the
    /// character after it stay as they are, but for a letter or digit that is the
    /// delimiter: that loses its `\`, with which it could mean something else.
    pub fn field(&mut self, delimiter: &[u8]) -> Result<Field, Error> {
        let mut text = Vec::new();
        text.try_reserve(self.rest.len())?;
        loop {
            match self.character() {
                [] => return Ok(Field { text, is_closed: false }),
                character if character == delimiter => return Ok(Field { text, is_closed: true }),
                b"\\" => {
                    let escaped = self.character();
                    if escaped != delimiter || !delimiter[0].is_ascii_alphanumeric() {
                        text.push(b'\\');
                    }
                    text.extend_from_slice(escaped);
                }
                character => text.extend_from_slice(character),
            }
        }
    }

    /// Whether the command, of which a line ended in a `\`, goes on with the next: it does
    /// in the list of a `g` or `v`, and in the new text of an `s`.
    pub fn goes_on(mut self) -> Result<bool, Error> {
        loop {
            match self.next() {
                Some(delimiter @ (b'/' | b'?')) => {
                    self.field(&[delimiter])?;
                }
                Some(b'\'') => {
                    self.next();
                }
                Some(b'0'..=b'9' | b'.' | b'$' | b'+' | b'-' | b'^' | b',' | b';') => {}
                Some(byte) if byte.is_ascii_whitespace() => {}
                Some(b'g' | b'v') => return Ok(true),
                Some(b's') => break,
                _ => return Ok(false),
            }
        }
        self.skip_blanks();
        self.number();
        let Ok(delimiter) = self.delimiter() else { return Ok(false) };
        Ok(self.field(delimiter)?.is_closed && !self.field(delimiter)?.is_closed)
    }

    /// The bytes of the next character, or none at the end.
    fn character(&mut self) -> &'a [u8] {
        let (character, rest) = self.rest.split_at(character_len(self.rest));
        self.rest = rest;
        character
    }
}

/// The length of the first character of `bytes`: a rune, or a byte that is no part of
/// one.
pub fn character_len(bytes: &[u8]) -> usize {
    match bytes.first() {
        None => 0,
        Some(0..=0x7f) => 1,
        Some(_) => (2..=4)
            .find(|&len| bytes.get(..len).is_some_and(|rune| core::str::from_utf8(rune).is_ok()))
            .unwrap_or(1),
    }
}
