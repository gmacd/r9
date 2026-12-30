//! From the text of a program to its words.

use alloc::vec::Vec;

use crate::Error;
use crate::text::escape;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keyword {
    Begin,
    End,
    Function,
    If,
    Else,
    While,
    For,
    Do,
    Break,
    Continue,
    Next,
    NextFile,
    Exit,
    Return,
    Delete,
    In,
    Getline,
    Print,
    Printf,
}

/// A function that every program has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Atan2,
    Close,
    Cos,
    Exp,
    Fflush,
    Gsub,
    Index,
    Int,
    Length,
    Log,
    Match,
    Rand,
    Sin,
    Split,
    Sprintf,
    Sqrt,
    Srand,
    Sub,
    Substr,
    System,
    ToLower,
    ToUpper,
    Utf,
}

/// An operator that an assignment can have before its `=`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Power,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    Less,
    LessOrEqual,
    Equal,
    NotEqual,
    Greater,
    GreaterOrEqual,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Token<'a> {
    End,
    Newline,
    Semicolon,
    Comma,
    LeftBrace,
    RightBrace,
    LeftParenthesis,
    RightParenthesis,
    LeftBracket,
    RightBracket,
    Question,
    Colon,
    Dollar,
    Not,
    And,
    Or,
    Pipe,
    Append,
    Increment,
    Decrement,
    Matches {
        is_negated: bool,
    },
    Compare(Comparison),
    Arithmetic(Arithmetic),
    Assign(Option<Arithmetic>),
    Number(f64),
    String(Vec<u8>),
    Name(&'a [u8]),
    /// A name with a parenthesis right after it.
    Called(&'a [u8]),
    Keyword(Keyword),
    Builtin(Builtin),
}

const KEYWORDS: [(&[u8], Keyword); 20] = [
    (b"BEGIN", Keyword::Begin),
    (b"END", Keyword::End),
    (b"break", Keyword::Break),
    (b"continue", Keyword::Continue),
    (b"delete", Keyword::Delete),
    (b"do", Keyword::Do),
    (b"else", Keyword::Else),
    (b"exit", Keyword::Exit),
    (b"for", Keyword::For),
    (b"func", Keyword::Function),
    (b"function", Keyword::Function),
    (b"getline", Keyword::Getline),
    (b"if", Keyword::If),
    (b"in", Keyword::In),
    (b"next", Keyword::Next),
    (b"nextfile", Keyword::NextFile),
    (b"print", Keyword::Print),
    (b"printf", Keyword::Printf),
    (b"return", Keyword::Return),
    (b"while", Keyword::While),
];

const BUILTINS: [(&[u8], Builtin); 23] = [
    (b"atan2", Builtin::Atan2),
    (b"close", Builtin::Close),
    (b"cos", Builtin::Cos),
    (b"exp", Builtin::Exp),
    (b"fflush", Builtin::Fflush),
    (b"gsub", Builtin::Gsub),
    (b"index", Builtin::Index),
    (b"int", Builtin::Int),
    (b"length", Builtin::Length),
    (b"log", Builtin::Log),
    (b"match", Builtin::Match),
    (b"rand", Builtin::Rand),
    (b"sin", Builtin::Sin),
    (b"split", Builtin::Split),
    (b"sprintf", Builtin::Sprintf),
    (b"sqrt", Builtin::Sqrt),
    (b"srand", Builtin::Srand),
    (b"sub", Builtin::Sub),
    (b"substr", Builtin::Substr),
    (b"system", Builtin::System),
    (b"tolower", Builtin::ToLower),
    (b"toupper", Builtin::ToUpper),
    (b"utf", Builtin::Utf),
];

/// The operators and other marks, a longer one before those it starts with.
const MARKS: [(&[u8], Token); 43] = [
    (b"**=", Token::Assign(Some(Arithmetic::Power))),
    (b"!~", Token::Matches { is_negated: true }),
    (b"!=", Token::Compare(Comparison::NotEqual)),
    (b"%=", Token::Assign(Some(Arithmetic::Remainder))),
    (b"&&", Token::And),
    (b"**", Token::Arithmetic(Arithmetic::Power)),
    (b"*=", Token::Assign(Some(Arithmetic::Multiply))),
    (b"++", Token::Increment),
    (b"+=", Token::Assign(Some(Arithmetic::Add))),
    (b"--", Token::Decrement),
    (b"-=", Token::Assign(Some(Arithmetic::Subtract))),
    (b"/=", Token::Assign(Some(Arithmetic::Divide))),
    (b"<=", Token::Compare(Comparison::LessOrEqual)),
    (b"==", Token::Compare(Comparison::Equal)),
    (b">=", Token::Compare(Comparison::GreaterOrEqual)),
    (b">>", Token::Append),
    (b"^=", Token::Assign(Some(Arithmetic::Power))),
    (b"||", Token::Or),
    (b"\n", Token::Newline),
    (b"!", Token::Not),
    (b"$", Token::Dollar),
    (b"%", Token::Arithmetic(Arithmetic::Remainder)),
    (b"(", Token::LeftParenthesis),
    (b")", Token::RightParenthesis),
    (b"*", Token::Arithmetic(Arithmetic::Multiply)),
    (b"+", Token::Arithmetic(Arithmetic::Add)),
    (b",", Token::Comma),
    (b"-", Token::Arithmetic(Arithmetic::Subtract)),
    (b"/", Token::Arithmetic(Arithmetic::Divide)),
    (b":", Token::Colon),
    (b";", Token::Semicolon),
    (b"<", Token::Compare(Comparison::Less)),
    (b"=", Token::Assign(None)),
    (b">", Token::Compare(Comparison::Greater)),
    (b"?", Token::Question),
    (b"[", Token::LeftBracket),
    (b"]", Token::RightBracket),
    (b"^", Token::Arithmetic(Arithmetic::Power)),
    (b"{", Token::LeftBrace),
    (b"|", Token::Pipe),
    (b"}", Token::RightBrace),
    (b"~", Token::Matches { is_negated: false }),
    (b"\r\n", Token::Newline),
];

/// Where the reading of a program is.
#[derive(Clone, Copy)]
pub struct Scanner<'a> {
    text: &'a [u8],
    at: usize,
    pub line: u32,
}

impl<'a> Scanner<'a> {
    pub fn new(text: &'a [u8]) -> Scanner<'a> {
        Scanner { text, at: 0, line: 1 }
    }

    /// The text from `start` to where the reading is.
    pub fn since(&self, start: usize) -> &'a [u8] {
        &self.text[start..self.at]
    }

    pub fn offset(&self) -> usize {
        self.at
    }

    /// Pass over blanks, a comment and the ends of lines that go on.
    pub fn skip_blanks(&mut self) {
        loop {
            let rest = &self.text[self.at..];
            match rest {
                [b' ' | b'\t' | b'\r', ..] if !rest.starts_with(b"\r\n") => self.at += 1,
                [b'#', ..] => self.at += rest.iter().take_while(|&&byte| byte != b'\n').count(),
                [b'\\', b'\n', ..] => self.pass_line(2),
                [b'\\', b'\r', b'\n', ..] => self.pass_line(3),
                _ => return,
            }
        }
    }

    fn pass_line(&mut self, len: usize) {
        self.at += len;
        self.line += 1;
    }

    /// The next word.  A `/` is always the operator: see [`Scanner::regexp`].
    pub fn next(&mut self) -> Result<Token<'a>, Error> {
        self.skip_blanks();
        let rest = &self.text[self.at..];
        let Some(&first) = rest.first() else { return Ok(Token::End) };
        let is_fraction = first == b'.' && rest.get(1).is_some_and(u8::is_ascii_digit);
        if first.is_ascii_digit() || is_fraction {
            let (number, len) = cformat::number::double(rest);
            self.at += len;
            return Ok(Token::Number(number));
        }
        if is_name_start(first) {
            return Ok(self.name());
        }
        if first == b'"' {
            return self.string();
        }
        let Some((mark, token)) = MARKS.iter().find(|(mark, _)| rest.starts_with(mark)) else {
            return Err(self.error("a character that means nothing"));
        };
        self.at += mark.len();
        self.line += u32::from(*token == Token::Newline);
        Ok(token.clone())
    }

    fn name(&mut self) -> Token<'a> {
        let rest = &self.text[self.at..];
        let len = name_len(rest);
        let name = &rest[..len];
        self.at += len;
        if let Some((_, keyword)) = KEYWORDS.iter().find(|(word, _)| *word == name) {
            return Token::Keyword(*keyword);
        }
        if let Some((_, builtin)) = BUILTINS.iter().find(|(word, _)| *word == name) {
            return Token::Builtin(*builtin);
        }
        if rest.get(len) == Some(&b'(') { Token::Called(name) } else { Token::Name(name) }
    }

    fn string(&mut self) -> Result<Token<'a>, Error> {
        let start = self.at + 1;
        let len = self.until(start, b'"').ok_or_else(|| self.error("a string without its end"))?;
        let string = &self.text[start..start + len];
        self.at = start + len + 1;
        self.line += string.iter().filter(|&&byte| byte == b'\n').count() as u32;
        Ok(Token::String(unescape(string)))
    }

    /// The regular expression whose first `/` has just been read, up to its last.
    pub fn regexp(&mut self) -> Result<&'a [u8], Error> {
        let start = self.at;
        let len = self.until(start, b'/');
        let len = len.filter(|len| !self.text[start..start + len].contains(&b'\n'));
        let len = len.ok_or_else(|| self.error("a regular expression without its end"))?;
        self.at = start + len + 1;
        Ok(&self.text[start..start + len])
    }

    /// How far it is from `start` to the byte `end`, unless the line ends before.
    fn until(&self, start: usize, end: u8) -> Option<usize> {
        let mut at = start;
        loop {
            match self.text.get(at..)? {
                [b'\\', _, ..] => at += 2,
                [byte, ..] if *byte == end => return Some(at - start),
                [] | [b'\n', ..] => return None,
                _ => at += 1,
            }
        }
    }

    fn error(&self, what: &str) -> Error {
        Error::at(self.line, what)
    }
}

/// `text`, that is what stands between quotes, with its escapes replaced.
pub fn unescape(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut rest = text;
    while let Some((&byte, after)) = rest.split_first() {
        rest = after;
        match (byte, after) {
            (b'\\', [b'\n', after @ ..]) => rest = after,
            (b'\\', [_, ..]) => rest = &after[escape(after, &mut out)..],
            _ => out.push(byte),
        }
    }
    out
}

fn is_name_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

/// The length of the name that `text` starts with, which is 0 if it doesn't.
fn name_len(text: &[u8]) -> usize {
    if !text.first().is_some_and(|&byte| is_name_start(byte)) {
        return 0;
    }
    text.iter().take_while(|&&byte| is_name_start(byte) || byte.is_ascii_digit()).count()
}

/// The name and the value of `text` if it is an assignment as an operand can be.
pub fn assignment(text: &[u8]) -> Option<(&[u8], &[u8])> {
    let len = name_len(text);
    match text.get(len..)? {
        [b'=', b'=', ..] => None,
        [b'=', value @ ..] if len > 0 => Some((&text[..len], value)),
        _ => None,
    }
}
