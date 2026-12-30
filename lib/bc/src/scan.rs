//! The words of a program.

use alloc::string::String;
use alloc::vec::Vec;

use crate::Error;
use crate::run::World;

const ERR_ENDED: Error = "unexpected end of the file";

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Token {
    /// The end of the file.
    End,
    Newline,
    /// A name, as its place in the alphabet.
    Letter(u8),
    /// A name with `[]` behind it.
    Array(u8),
    Word(Word),
    Number(String),
    Text(String),
    Point,
    /// A character that means something alone, such as `(`.
    Mark(u8),
    /// `+ - * / % ^`.
    Operator(u8),
    /// One of these with a `=` behind it.
    Assign(u8),
    Increment,
    Decrement,
    Compare(Comparison),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comparison {
    Equal,
    Unequal,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    Auto,
    Break,
    Define,
    For,
    Ibase,
    If,
    Length,
    Obase,
    Print,
    Quit,
    Return,
    Scale,
    Sqrt,
    While,
}

const WORDS: [(&str, Word); 14] = [
    ("auto", Word::Auto),
    ("break", Word::Break),
    ("define", Word::Define),
    ("for", Word::For),
    ("ibase", Word::Ibase),
    ("if", Word::If),
    ("length", Word::Length),
    ("obase", Word::Obase),
    ("print", Word::Print),
    ("quit", Word::Quit),
    ("return", Word::Return),
    ("scale", Word::Scale),
    ("sqrt", Word::Sqrt),
    ("while", Word::While),
];

/// The line that is being read, of which no more is taken from the world than is needed.
#[derive(Default)]
pub struct Scanner {
    line: Vec<u8>,
    at: usize,
    number: usize,
    has_ended: bool,
    peeked: Option<Token>,
}

impl Scanner {
    /// The number of the line, from 1.
    pub fn line_number(&self) -> usize {
        self.number
    }

    /// Drop the rest of the line.
    pub fn skip_line(&mut self) {
        self.at = self.line.len();
        self.peeked = None;
    }

    pub fn peek(&mut self, world: &mut dyn World) -> Result<&Token, Error> {
        if self.peeked.is_none() {
            self.peeked = Some(self.scan(world)?);
        }
        Ok(self.peeked.as_ref().unwrap_or(&Token::End))
    }

    pub fn next(&mut self, world: &mut dyn World) -> Result<Token, Error> {
        match self.peeked.take() {
            Some(token) => Ok(token),
            None => self.scan(world),
        }
    }

    /// Have the next line, if this one is used up, and say whether there is one.
    fn fill(&mut self, world: &mut dyn World) -> Result<bool, Error> {
        if self.at < self.line.len() {
            return Ok(true);
        }
        if self.has_ended {
            return Ok(false);
        }
        self.line.clear();
        self.at = 0;
        if world.read_line(&mut self.line)? {
            self.number += 1;
            self.line.push(b'\n');
        } else {
            self.has_ended = true;
        }
        Ok(!self.has_ended)
    }

    /// The next byte, which isn't taken.  A `\` at the end of a line joins the next one to it.
    fn byte(&mut self, world: &mut dyn World) -> Result<Option<u8>, Error> {
        while self.line[self.at..] == *b"\\\n" {
            self.at = self.line.len();
            if !self.fill(world)? {
                return Ok(None);
            }
        }
        Ok(self.line.get(self.at).copied())
    }

    /// Take the bytes for which `is_part` holds.
    fn run(
        &mut self,
        world: &mut dyn World,
        is_part: impl Fn(u8) -> bool,
    ) -> Result<String, Error> {
        let mut run = String::new();
        while let Some(byte) = self.byte(world)?.filter(|&byte| is_part(byte)) {
            run.push(char::from(byte));
            self.at += 1;
        }
        Ok(run)
    }

    fn takes(&mut self, world: &mut dyn World, wanted: u8) -> Result<bool, Error> {
        let is_there = self.byte(world)? == Some(wanted);
        self.at += usize::from(is_there);
        Ok(is_there)
    }

    fn scan(&mut self, world: &mut dyn World) -> Result<Token, Error> {
        let first = loop {
            if !self.fill(world)? {
                return Ok(Token::End);
            }
            let Some(byte) = self.byte(world)? else { return Ok(Token::End) };
            match byte {
                b' ' | b'\t' | b'\r' => self.at += 1,
                b'/' if self.line.get(self.at + 1) == Some(&b'*') => self.skip_comment(world)?,
                _ => break byte,
            }
        };
        match first {
            b'a'..=b'z' => {
                let word = self.run(world, |byte| byte.is_ascii_lowercase())?;
                if word.len() == 1 {
                    let rest = self.line[self.at..].trim_ascii_start();
                    let inner = rest.strip_prefix(b"[").map(<[u8]>::trim_ascii_start);
                    let Some(end) = inner.and_then(|inner| inner.strip_prefix(b"]")) else {
                        return Ok(Token::Letter(first - b'a'));
                    };
                    self.at = self.line.len() - end.len();
                    return Ok(Token::Array(first - b'a'));
                }
                let word = WORDS.iter().find(|(name, _)| *name == word);
                return word.map(|&(_, word)| Token::Word(word)).ok_or("unknown word");
            }
            b'0'..=b'9' | b'A'..=b'F' | b'.' => return self.number(world),
            b'"' => return self.text(world),
            _ => self.at += 1,
        }
        Ok(match first {
            b'\n' => Token::Newline,
            b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b';' => Token::Mark(first),
            b'+' | b'-' | b'*' | b'/' | b'%' | b'^' => {
                if self.takes(world, b'=')? {
                    Token::Assign(first)
                } else if first == b'+' && self.takes(world, b'+')? {
                    Token::Increment
                } else if first == b'-' && self.takes(world, b'-')? {
                    Token::Decrement
                } else {
                    Token::Operator(first)
                }
            }
            b'=' | b'<' | b'>' | b'!' => {
                let has_equals = self.takes(world, b'=')?;
                match (first, has_equals) {
                    (b'=', false) => Token::Assign(b'='),
                    (b'=', true) => Token::Compare(Comparison::Equal),
                    (b'<', false) => Token::Compare(Comparison::Less),
                    (b'<', true) => Token::Compare(Comparison::LessOrEqual),
                    (b'>', false) => Token::Compare(Comparison::Greater),
                    (b'>', true) => Token::Compare(Comparison::GreaterOrEqual),
                    (_, true) => Token::Compare(Comparison::Unequal),
                    _ => return Err("there is no ! operator"),
                }
            }
            _ => return Err("unknown character"),
        })
    }

    fn number(&mut self, world: &mut dyn World) -> Result<Token, Error> {
        let is_digit = |byte: u8| matches!(byte, b'0'..=b'9' | b'A'..=b'F');
        let mut digits = self.run(world, is_digit)?;
        if self.takes(world, b'.')? {
            digits.push('.');
            digits.push_str(&self.run(world, is_digit)?);
        }
        Ok(if digits == "." { Token::Point } else { Token::Number(digits) })
    }

    fn skip_comment(&mut self, world: &mut dyn World) -> Result<(), Error> {
        self.at += 2;
        loop {
            let rest = &self.line[self.at..];
            if let Some(end) = rest.windows(2).position(|pair| pair == b"*/") {
                self.at += end + 2;
                return Ok(());
            }
            self.at = self.line.len();
            if !self.fill(world)? {
                return Err(ERR_ENDED);
            }
        }
    }

    /// A text in quotes, which can have several lines.
    fn text(&mut self, world: &mut dyn World) -> Result<Token, Error> {
        self.at += 1;
        let mut text = Vec::new();
        loop {
            let rest = &self.line[self.at..];
            let end = rest.iter().position(|&byte| byte == b'"');
            text.extend_from_slice(&rest[..end.unwrap_or(rest.len())]);
            if let Some(end) = end {
                self.at += end + 1;
                return Ok(Token::Text(String::from_utf8_lossy(&text).into()));
            }
            self.at = self.line.len();
            if !self.fill(world)? {
                return Err(ERR_ENDED);
            }
        }
    }
}
