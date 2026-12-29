//! Reading the input by the character: blanks, comments, unquoted and quoted words, and
//! the bodies of here documents.

use alloc::vec::Vec;

use crate::{Error, MAX_COMMAND, MAX_WORD};

/// Words that mean something at the start of a command.
const KEYWORDS: [&[u8]; 10] =
    [b"for", b"in", b"while", b"if", b"not", b"switch", b"fn", b"~", b"!", b"@"];

/// Why there is no command.
pub enum Stop {
    NeedMore,
    Error(Error),
}

pub type Result<T> = core::result::Result<T, Stop>;

/// Whether an unquoted word may have `byte`.
pub fn is_word_byte(byte: u8) -> bool {
    !matches!(
        byte,
        b' ' | b'\t'
            | b'\n'
            | b'#'
            | b';'
            | b'&'
            | b'|'
            | b'^'
            | b'$'
            | b'='
            | b'`'
            | b'\''
            | b'{'
            | b'}'
            | b'('
            | b')'
            | b'<'
            | b'>'
    )
}

/// Whether an unquoted word after `$` goes on through `byte`.
pub fn is_name_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'*' | 0x80..)
}

/// Whether `bytes` can be written after `$` without quotes.  A `%` can by itself, for the commands
/// of an editor.
pub fn is_name(bytes: &[u8]) -> bool {
    bytes == b"%" || bytes.iter().copied().all(is_name_byte)
}

/// Whether `bytes` can be written as a word without quotes.
pub fn is_unquoted(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().copied().all(is_word_byte)
}

pub fn is_keyword(bytes: &[u8]) -> bool {
    KEYWORDS.contains(&bytes)
}

/// A place in the input.  Every look at what is there says [`Stop::NeedMore`] past the
/// end, or, when no more can come, finds one newline there and then an error.
pub struct Scanner<'a> {
    input: &'a [u8],
    is_last: bool,
    pub at: usize,
    pub line: usize,
    /// The markers whose bodies start after the next newline.
    markers: Vec<Vec<u8>>,
    /// The bodies read, in the order of their markers.
    pub bodies: Vec<&'a [u8]>,
}

impl<'a> Scanner<'a> {
    pub fn new(input: &'a [u8], is_last: bool) -> Scanner<'a> {
        Scanner { input, is_last, at: 0, line: 1, markers: Vec::new(), bodies: Vec::new() }
    }

    /// The length of the input read.
    pub fn consumed(&self) -> usize {
        self.at.min(self.input.len())
    }

    pub fn error(&self, message: impl Into<alloc::string::String>) -> Stop {
        Stop::Error(Error::on_line(self.line, message))
    }

    pub fn peek(&self) -> Result<u8> {
        self.peek_at(0)
    }

    /// The byte `ahead` of the next.
    pub fn peek_at(&self, ahead: usize) -> Result<u8> {
        let at = self.at + ahead;
        if at >= MAX_COMMAND {
            return Err(self.error("command too long"));
        }
        match self.input.get(at) {
            Some(&byte) => Ok(byte),
            None if !self.is_last => Err(Stop::NeedMore),
            None if at == self.input.len() => Ok(b'\n'),
            None => Err(self.end()),
        }
    }

    /// The error of the input ending too soon, which is of its last line.
    fn end(&self) -> Stop {
        let lines = self.input.split_inclusive(|&byte| byte == b'\n').count();
        Stop::Error(Error::on_line(lines.max(1), "unexpected end of input"))
    }

    pub fn skip(&mut self, byte: u8) -> Result<bool> {
        let is_next = self.peek()? == byte;
        self.at += usize::from(is_next);
        Ok(is_next)
    }

    /// Skip blanks, newlines after a backslash, and a comment.  A backslash that ends
    /// all input is as one before a newline.
    pub fn skip_blanks(&mut self) -> Result<()> {
        loop {
            match self.peek()? {
                b' ' | b'\t' => self.at += 1,
                b'\\' if self.peek_at(1)? == b'\n' => {
                    let is_end = self.at + 1 == self.input.len();
                    self.at += if is_end { 1 } else { 2 };
                    self.line += usize::from(!is_end);
                }
                b'#' => {
                    while self.peek()? != b'\n' {
                        self.at += 1;
                    }
                    return Ok(());
                }
                _ => return Ok(()),
            }
        }
    }

    /// Skip what [`Scanner::skip_blanks`] does and newlines.
    pub fn skip_lines(&mut self) -> Result<()> {
        loop {
            self.skip_blanks()?;
            if self.peek()? != b'\n' {
                return Ok(());
            }
            self.newline()?;
        }
    }

    /// Read a newline that ends a line of commands, and the here documents after it.
    pub fn newline(&mut self) -> Result<()> {
        self.at += 1;
        self.line += 1;
        for marker in core::mem::take(&mut self.markers) {
            let start = self.at;
            loop {
                let line = self.at;
                while self.peek()? != b'\n' {
                    self.at += 1;
                }
                let end = self.at;
                self.at += 1;
                self.line += 1;
                if self.input[line..end] == marker {
                    self.bodies.push(&self.input[start..line]);
                    break;
                }
            }
        }
        Ok(())
    }

    /// Have the lines after the next newline be a here document.
    pub fn expect_body(&mut self, marker: Vec<u8>) {
        self.markers.push(marker);
    }

    /// Whether an unquoted word starts here.
    pub fn is_at_word(&self) -> Result<bool> {
        let byte = self.peek()?;
        Ok(is_word_byte(byte) && !(byte == b'\\' && self.peek_at(1)? == b'\n'))
    }

    /// Read the bytes from here that are of an unquoted word.
    pub fn unquoted(&mut self) -> Result<&'a [u8]> {
        let start = self.at;
        while self.is_at_word()? {
            self.at += 1;
        }
        self.word_from(start)
    }

    /// Read the bytes from here that are of a variable's name.
    pub fn name(&mut self) -> Result<&'a [u8]> {
        let start = self.at;
        if self.skip(b'%')? {
            return self.word_from(start);
        }
        while is_name_byte(self.peek()?) {
            self.at += 1;
        }
        self.word_from(start)
    }

    fn word_from(&self, start: usize) -> Result<&'a [u8]> {
        if self.at - start > MAX_WORD {
            return Err(self.error("word too long"));
        }
        Ok(&self.input[start..self.at])
    }

    /// Read a word in quotes, of which the first is next.
    pub fn quoted(&mut self) -> Result<Vec<u8>> {
        let mut word = Vec::new();
        self.at += 1;
        loop {
            let byte = self.peek()?;
            self.at += 1;
            if byte == b'\'' {
                if self.peek()? != b'\'' {
                    return Ok(word);
                }
                self.at += 1;
            }
            self.line += usize::from(byte == b'\n');
            if word.len() == MAX_WORD {
                return Err(self.error("word too long"));
            }
            word.push(byte);
        }
    }

    /// The keyword that is next.  A word that a written `^` follows isn't one.
    pub fn keyword(&mut self) -> Result<Option<&'a [u8]>> {
        let start = self.at;
        let word = self.unquoted()?;
        let is_joined = self.peek()? == b'^';
        self.at = start;
        Ok(if is_keyword(word) && !is_joined { Some(word) } else { None })
    }

    /// Read a descriptor's number.
    pub fn descriptor(&mut self) -> Result<u32> {
        let start = self.at;
        while self.peek()?.is_ascii_digit() {
            self.at += 1;
        }
        let digits = core::str::from_utf8(&self.input[start..self.at]).unwrap_or_default();
        digits.parse().map_err(|_| self.error("bad descriptor"))
    }
}
