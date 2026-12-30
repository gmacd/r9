//! Characters, escapes, and regular expressions as a program writes them.

use alloc::boxed::Box;
use alloc::vec::Vec;

use regexp::{Options, Regexp, decode};

/// The most digits of a character's number after `\x`.
const HEX_MAX: usize = 6;

/// The characters that mean something in a regular expression.
const SPECIAL: &[u8] = b".*+?[]()|\\^$-";

/// Add to `out` what the escape means whose backslash is before `text`, and return the length of
/// the rest of it.  A character that means nothing stands for itself.
pub fn escape(text: &[u8], out: &mut Vec<u8>) -> usize {
    let Some((_, len)) = decode(text) else {
        out.push(b'\\');
        return 0;
    };
    match special(text) {
        Some((byte, len)) => {
            byte.add_to(out);
            len
        }
        None => {
            out.extend_from_slice(&text[..len]);
            len
        }
    }
}

/// What an escape with a meaning of its own stands for.
enum Escaped {
    Byte(u8),
    Rune(char),
}

impl Escaped {
    fn add_to(&self, out: &mut Vec<u8>) {
        match self {
            Escaped::Byte(byte) => out.push(*byte),
            Escaped::Rune(rune) => push_rune(out, *rune),
        }
    }
}

/// What the escape `text`, without its backslash, stands for if it has a meaning, and its length.
fn special(text: &[u8]) -> Option<(Escaped, usize)> {
    let byte = match text.first()? {
        b'a' => 0x07,
        b'b' => 0x08,
        b't' => b'\t',
        b'n' => b'\n',
        b'v' => 0x0b,
        b'f' => 0x0c,
        b'r' => b'\r',
        b'0'..=b'7' => {
            let digits = text.iter().take(3).take_while(|byte| (b'0'..=b'7').contains(byte));
            let len = digits.clone().count();
            let number = digits.fold(0, |number, digit| number * 8 + u32::from(digit - b'0'));
            return Some((Escaped::Byte(number as u8), len));
        }
        b'x' => {
            let digits = text[1..].iter().take(HEX_MAX);
            let digits = digits.map_while(|&byte| char::from(byte).to_digit(16));
            let len = digits.clone().count();
            let number = digits.fold(0, |number, digit| number * 16 + digit);
            return (len > 0).then_some((Escaped::Rune(rune(number)), 1 + len));
        }
        _ => return None,
    };
    Some((Escaped::Byte(byte), 1))
}

/// The character `number`, or the one for an unknown character if there is none.
pub fn rune(number: u32) -> char {
    char::from_u32(number).unwrap_or(char::REPLACEMENT_CHARACTER)
}

pub fn push_rune(out: &mut Vec<u8>, rune: char) {
    out.extend_from_slice(rune.encode_utf8(&mut [0; 4]).as_bytes());
}

/// How many characters `text` has.
pub fn count(text: &[u8]) -> usize {
    if text.is_ascii() { text.len() } else { characters(text).count() }
}

/// The offset of the character `number`, counting from 0, or the length of `text`.
pub fn offset(text: &[u8], number: usize) -> usize {
    if text.is_ascii() {
        return number.min(text.len());
    }
    characters(text).take(number).map(<[u8]>::len).sum()
}

/// The characters of `text`, a byte that is part of none being one.
pub fn characters(text: &[u8]) -> impl Iterator<Item = &[u8]> {
    let mut rest = text;
    core::iter::from_fn(move || {
        let (_, len) = decode(rest)?;
        let (character, after) = rest.split_at(len);
        rest = after;
        Some(character)
    })
}

/// `text` with each letter that has one other form in the case `change` gives in that.
pub fn change_case<I: Iterator<Item = char>>(text: &[u8], change: fn(char) -> I) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    for character in characters(text) {
        let letter = core::str::from_utf8(character).ok().and_then(|text| text.chars().next());
        let mut changed = letter.into_iter().flat_map(change);
        match (changed.next(), changed.next()) {
            (Some(changed), None) => push_rune(&mut out, changed),
            _ => out.extend_from_slice(character),
        }
    }
    out
}

/// Compile the expression `pattern` of a program.
pub fn compile(pattern: &[u8]) -> Result<Regexp, regexp::Error> {
    let options = Options { one_line: true, may_be_empty: true, ..Options::default() };
    Regexp::with_options(translate(pattern), options)
}

/// `pattern` in the notation of the `regexp` crate: that has fewer escapes, and no `-` at an end of
/// a class.
fn translate(pattern: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(pattern.len() + 8);
    let mut rest = pattern;
    while let Some(&byte) = rest.first() {
        match byte {
            b'[' => {
                out.push(byte);
                rest = class(&rest[1..], &mut out);
            }
            b'\\' if rest.len() > 1 => rest = &rest[literal(rest, &mut out)..],
            _ => {
                out.push(byte);
                rest = &rest[1..];
            }
        }
    }
    out
}

/// Add the class that `text` starts with, after its bracket, to `out`, and return what follows it.
fn class<'a>(text: &'a [u8], out: &mut Vec<u8>) -> &'a [u8] {
    let mut rest = text;
    if let [b'^', after @ ..] = rest {
        out.push(b'^');
        rest = after;
    }
    while let Some(&byte) = rest.first() {
        if byte == b']' {
            out.push(byte);
            return &rest[1..];
        }
        rest = &rest[literal(rest, out)..];
        if let [b'-', end, ..] = rest
            && *end != b']'
        {
            out.push(b'-');
            rest = &rest[1 + literal(&rest[1..], out)..];
        }
    }
    rest
}

/// Add the character that `text` starts with, or that its escape stands for, to `out` so that it is
/// a literal there.  Return the length it had.
fn literal(text: &[u8], out: &mut Vec<u8>) -> usize {
    let mut character = Vec::new();
    let len = match text {
        [b'\\', after @ ..] if !after.is_empty() => match special(after) {
            Some((Escaped::Byte(byte), len)) => {
                push_rune(&mut character, char::from(byte));
                1 + len
            }
            _ => 1 + escape(after, &mut character),
        },
        _ => {
            let len = decode(text).map_or(0, |(_, len)| len);
            character.extend_from_slice(&text[..len]);
            len
        }
    };
    if character.first().is_some_and(|byte| SPECIAL.contains(byte)) {
        out.push(b'\\');
    }
    out.extend_from_slice(&character);
    len
}

/// What the fields of a text are separated by.
pub enum Separator {
    Blanks,
    /// This character, and newline.
    Character(Vec<u8>),
    /// Nothing: each character is a field.
    Nothing,
    Regexp(Box<Regexp>),
}

impl Separator {
    /// The one that `text` means.  With `has_lines` a newline always separates.
    pub fn new(text: &[u8], has_lines: bool) -> Result<Separator, regexp::Error> {
        Ok(match text {
            b"" => Separator::Nothing,
            b" " => Separator::Blanks,
            _ if characters(text).nth(1).is_none() => Separator::Character(text.into()),
            _ if has_lines => {
                compile(text)?;
                Separator::Regexp(compile(&[b"(", text, b")|\n"].concat())?.into())
            }
            _ => Separator::Regexp(compile(text)?.into()),
        })
    }

    /// Give each field of `text` to `field`.
    pub fn split(&self, text: &[u8], field: &mut dyn FnMut(&[u8])) {
        if text.is_empty() {
            return;
        }
        match self {
            Separator::Blanks => {
                let fields = text.split(|byte| matches!(byte, b' ' | b'\t' | b'\n'));
                fields.filter(|text| !text.is_empty()).for_each(field);
            }
            Separator::Character(separator) => {
                let mut start = 0;
                let mut at = 0;
                while at < text.len() {
                    let len = if text[at] == b'\n' {
                        1
                    } else if text[at..].starts_with(separator) {
                        separator.len()
                    } else {
                        at += 1;
                        continue;
                    };
                    field(&text[start..at]);
                    at += len;
                    start = at;
                }
                field(&text[start..]);
            }
            Separator::Nothing => characters(text).for_each(field),
            Separator::Regexp(regexp) => split(regexp, text, field),
        }
    }
}

/// Give each part of `text` that matches of `regexp` separate to `field`.  Empty matches don't.
pub fn split(regexp: &Regexp, text: &[u8], field: &mut dyn FnMut(&[u8])) {
    if text.is_empty() {
        return;
    }
    let mut start = 0;
    for found in regexp.find_all(text).filter(|found| !found.range().is_empty()) {
        field(&text[start..found.start()]);
        start = found.end();
    }
    field(&text[start..]);
}

/// `text` with the first match of `regexp`, or each of them, replaced, and how many there were.
pub fn substitute(
    regexp: &Regexp,
    replacement: &[u8],
    text: &[u8],
    is_global: bool,
) -> (Vec<u8>, usize) {
    let mut out = Vec::new();
    let mut count = 0;
    let mut start = 0;
    for found in regexp.find_all(text).take(if is_global { usize::MAX } else { 1 }) {
        out.extend_from_slice(&text[start..found.start()]);
        replace(replacement, &text[found.range()], &mut out);
        start = found.end();
        count += 1;
    }
    out.extend_from_slice(&text[start..]);
    (out, count)
}

/// Add `replacement` for the match `found` to `out`.
fn replace(replacement: &[u8], found: &[u8], out: &mut Vec<u8>) {
    let mut rest = replacement;
    loop {
        rest = match rest {
            [] => return,
            [b'\\', b'\\', b'\\', b'&', after @ ..] => {
                out.extend_from_slice(b"\\&");
                after
            }
            [b'\\', b'\\', b'&', after @ ..] => {
                out.push(b'\\');
                out.extend_from_slice(found);
                after
            }
            [b'\\', b'&', after @ ..] => {
                out.push(b'&');
                after
            }
            [b'\\', b'\\', after @ ..] => {
                out.extend_from_slice(b"\\\\");
                after
            }
            [b'&', after @ ..] => {
                out.extend_from_slice(found);
                after
            }
            [byte, after @ ..] => {
                out.push(*byte);
                after
            }
        }
    }
}
