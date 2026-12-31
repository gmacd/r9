//! The words of rules: text, and variables that the message gives a value.

use alloc::vec::Vec;

use super::{ERR_PAIRS, ERR_QUOTE, ERR_TWICE_ADDED, ERR_VARIABLE, ERR_WORD, Object, State};
use crate::attributes::skip_blanks;
use crate::{ERR_LONG, add, push};

/// The most bytes in a word.
const WORD_MAX: usize = 4096;

/// What a variable counts as, which is the longest name with its `$`.
const VARIABLE: usize = 5;

/// A variable that the message gives a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Special {
    /// `$0` to `$9`.
    Group(usize),
    Field(Object),
    Attributes,
    File,
    Dir,
}

impl Special {
    fn named(name: &[u8]) -> Option<Special> {
        Some(match name {
            [digit @ b'0'..=b'9'] => Special::Group(usize::from(digit - b'0')),
            b"src" => Special::Field(Object::Src),
            b"dst" => Special::Field(Object::Dst),
            b"wdir" => Special::Field(Object::Wdir),
            b"type" => Special::Field(Object::Type),
            b"data" => Special::Field(Object::Data),
            b"attr" => Special::Attributes,
            b"file" => Special::File,
            b"dir" => Special::Dir,
            _ => return None,
        })
    }

    fn name(self) -> &'static [u8] {
        match self {
            Special::Group(n) => &b"0123456789"[n..=n],
            Special::Field(object) => object.name().as_bytes(),
            Special::Attributes => b"attr",
            Special::File => b"file",
            Special::Dir => b"dir",
        }
    }
}

/// Which variables a word may have.
#[derive(Clone, Copy)]
pub(super) enum Known<'a> {
    /// None, and a `$` is itself.
    Nothing,
    /// Those that the rules set.
    Own(&'a [(Vec<u8>, Vec<u8>)]),
    /// Those of the message first, then those that the rules set.
    All(&'a [(Vec<u8>, Vec<u8>)]),
}

#[derive(Debug, PartialEq, Eq)]
enum Piece {
    Text(Vec<u8>),
    Value(Special),
}

/// An argument: text, no two pieces of which are side by side, and variables.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Word {
    pieces: Vec<Piece>,
    /// The bytes of its text, and [`VARIABLE`] for each variable.
    len: usize,
}

impl Word {
    /// The word at the front of `line`, and what is after it.
    pub(super) fn read<'a>(line: &'a [u8], known: Known) -> Result<(Word, &'a [u8]), &'static str> {
        let mut word = Word::default();
        let mut is_quoted = false;
        let mut at = 0;
        while let Some(&byte) = line.get(at) {
            at += 1;
            match byte {
                b'\'' if is_quoted && line.get(at) == Some(&b'\'') => {
                    word.add(b"'")?;
                    at += 1;
                }
                b'\'' => is_quoted = !is_quoted,
                b' ' | b'\t' if !is_quoted => {
                    at -= 1;
                    break;
                }
                b'$' if !is_quoted => {
                    let name = variable(&line[at..]);
                    at += name.len();
                    word.add_variable(name, known)?;
                }
                _ => word.add(&[byte])?,
            }
            if word.len > WORD_MAX {
                return Err(ERR_WORD);
            }
        }
        if is_quoted { Err(ERR_QUOTE) } else { Ok((word, &line[at..])) }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    /// The word if it is only text.
    pub(super) fn as_text(&self) -> Option<&[u8]> {
        match &self.pieces[..] {
            [] => Some(b""),
            [Piece::Text(text)] => Some(text),
            _ => None,
        }
    }

    pub(super) fn has(&self, special: Special) -> bool {
        self.pieces.contains(&Piece::Value(special))
    }

    /// The word with the values that `state` has, which is an error beyond `most` bytes.
    pub(super) fn expand(&self, state: &State, most: usize) -> Result<Vec<u8>, &'static str> {
        let mut to = Vec::new();
        for piece in &self.pieces {
            match piece {
                Piece::Text(text) => add(&mut to, text)?,
                Piece::Value(special) => state.write(*special, &mut to)?,
            }
            if to.len() > most {
                return Err(ERR_LONG);
            }
        }
        Ok(to)
    }

    /// Add what reads as this word to `to`.
    pub(super) fn write(&self, to: &mut Vec<u8>) -> Result<(), &'static str> {
        if self.pieces.is_empty() {
            return write_text(b"", to);
        }
        let mut is_after_value = false;
        for piece in &self.pieces {
            match piece {
                Piece::Value(special) => {
                    add(to, b"$")?;
                    add(to, special.name())?;
                }
                Piece::Text(text) => {
                    let goes_on = is_after_value && text[0].is_ascii_alphanumeric();
                    if goes_on { quote(text, to)? } else { write_text(text, to)? }
                }
            }
            is_after_value = matches!(piece, Piece::Value(_));
        }
        Ok(())
    }

    /// The word as `name=value` as often as it is there, read as the attributes of a message are.
    /// A variable is part of one value, whatever it will hold.
    pub(super) fn pairs(&self) -> Result<Vec<(Vec<u8>, Word)>, &'static str> {
        let mut pairs: Vec<(Vec<u8>, Word)> = Vec::new();
        let mut name = Vec::new();
        let mut value: Option<Word> = None;
        let mut is_quoted = false;
        for piece in &self.pieces {
            let text = match piece {
                Piece::Value(special) => {
                    let value = value.as_mut().ok_or(ERR_PAIRS)?;
                    value.add_special(*special)?;
                    continue;
                }
                Piece::Text(text) => text,
            };
            let mut at = 0;
            while let Some(&byte) = text.get(at) {
                at += 1;
                let Some(word) = &mut value else {
                    match byte {
                        b'=' if !name.is_empty() => value = Some(Word::default()),
                        b' ' | b'\t' if name.is_empty() => {}
                        b' ' | b'\t' | b'\'' | b'=' => return Err(ERR_PAIRS),
                        _ => add(&mut name, &[byte])?,
                    }
                    continue;
                };
                match byte {
                    b'\'' if is_quoted && text.get(at) == Some(&b'\'') => {
                        word.add(b"'")?;
                        at += 1;
                    }
                    b'\'' => is_quoted = !is_quoted,
                    b' ' | b'\t' if !is_quoted => {
                        let word = value.take().unwrap_or_default();
                        push_pair(&mut pairs, core::mem::take(&mut name), word)?;
                    }
                    _ => word.add(&[byte])?,
                }
            }
        }
        match value {
            Some(word) if !is_quoted => push_pair(&mut pairs, name, word)?,
            None if name.is_empty() && !pairs.is_empty() => {}
            _ => return Err(ERR_PAIRS),
        }
        Ok(pairs)
    }

    fn add(&mut self, text: &[u8]) -> Result<(), &'static str> {
        if text.is_empty() {
            return Ok(());
        }
        self.len += text.len();
        if let Some(Piece::Text(last)) = self.pieces.last_mut() {
            return add(last, text);
        }
        let mut piece = Vec::new();
        add(&mut piece, text)?;
        push(&mut self.pieces, Piece::Text(piece))
    }

    fn add_special(&mut self, special: Special) -> Result<(), &'static str> {
        self.len += VARIABLE;
        push(&mut self.pieces, Piece::Value(special))
    }

    /// Add the variable `name`, or a `$` if there is no name.
    fn add_variable(&mut self, name: &[u8], known: Known) -> Result<(), &'static str> {
        let (own, special) = match known {
            Known::Own(own) => (own, None),
            Known::All(own) => (own, Special::named(name)),
            Known::Nothing => (&[][..], None),
        };
        if name.is_empty() || matches!(known, Known::Nothing) {
            self.add(b"$")?;
            return self.add(name);
        }
        if let Some(special) = special {
            return self.add_special(special);
        }
        let (_, value) = own.iter().find(|(known, _)| known == name).ok_or(ERR_VARIABLE)?;
        self.add(value)
    }
}

fn push_pair(
    pairs: &mut Vec<(Vec<u8>, Word)>,
    name: Vec<u8>,
    value: Word,
) -> Result<(), &'static str> {
    if pairs.iter().any(|(known, _)| *known == name) {
        return Err(ERR_TWICE_ADDED);
    }
    push(pairs, (name, value))
}

/// The name of a variable at the front of `text`, after its `$`: one digit, or a letter and all
/// letters and digits after it.
fn variable(text: &[u8]) -> &[u8] {
    let len = match text.first() {
        Some(byte) if byte.is_ascii_digit() => 1,
        _ => text.iter().take_while(|byte| byte.is_ascii_alphanumeric()).count(),
    };
    &text[..len]
}

/// Add what reads as the word `text` to `to`.
pub(super) fn write_text(text: &[u8], to: &mut Vec<u8>) -> Result<(), &'static str> {
    if text.is_empty() || text.iter().any(|byte| b" \t'$#".contains(byte)) {
        return quote(text, to);
    }
    add(to, text)
}

/// Add `text` in quotes to `to`.
fn quote(text: &[u8], to: &mut Vec<u8>) -> Result<(), &'static str> {
    add(to, b"'")?;
    for part in text.split_inclusive(|&byte| byte == b'\'') {
        add(to, part)?;
        if part.ends_with(b"'") {
            add(to, b"'")?;
        }
    }
    add(to, b"'")
}

/// Whether nothing but a note is left of a line.
pub(super) fn is_done(rest: &[u8]) -> bool {
    matches!(skip_blanks(rest).first(), None | Some(b'#'))
}
