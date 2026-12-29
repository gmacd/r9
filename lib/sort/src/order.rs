//! The order of two lines: the rules, the keys and where they are in a line.

use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ops::Range;

use crate::character::{Significant, blanks, is_blank, length_of};
use crate::number::{Number, month};

/// What a key is compared as.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub enum Kind {
    #[default]
    Text,
    /// `-n`.
    Number,
    /// `-g`.
    Exponent,
    /// `-M`.
    Month,
}

/// How keys are compared.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Rules {
    pub kind: Kind,
    /// `-d`.
    pub dictionary: bool,
    /// `-f`.
    pub fold: bool,
    /// `-i`.
    pub printable: bool,
    /// `-w`.
    pub no_blanks: bool,
    /// `-r`.
    pub reverse: bool,
}

impl Rules {
    /// Take the rule that `letter` stands for, and return whether there is one.  Of the letters
    /// for a [`Kind`] the last counts.
    pub fn set(&mut self, letter: char) -> bool {
        match letter {
            'n' => self.kind = Kind::Number,
            'g' => self.kind = Kind::Exponent,
            'M' => self.kind = Kind::Month,
            'd' => self.dictionary = true,
            'f' => self.fold = true,
            'i' => self.printable = true,
            'w' => self.no_blanks = true,
            'r' => self.reverse = true,
            _ => return false,
        }
        true
    }

    fn compare(&self, one: &[u8], other: &[u8]) -> Ordering {
        let numbers = |has_exponent| {
            let [one, other] = [one, other].map(|key| Number::parse(key, has_exponent));
            one.compare(&other)
        };
        let order = match self.kind {
            Kind::Number => numbers(false),
            Kind::Exponent => numbers(true),
            Kind::Month => month(one).cmp(&month(other)),
            Kind::Text if self.dictionary || self.fold || self.printable || self.no_blanks => {
                let same = one.iter().zip(other).take_while(|(a, b)| a == b && a.is_ascii());
                let same = same.count();
                Significant::new(&one[same..], *self).cmp(Significant::new(&other[same..], *self))
            }
            Kind::Text => one.cmp(other),
        };
        if self.reverse { order.reverse() } else { order }
    }
}

/// A place in a line: so many fields and then so many characters from its start.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Position {
    pub fields: usize,
    pub characters: usize,
    /// The blanks before the characters are not counted.
    pub skips_blanks: bool,
}

/// A part of the line, and how it is compared.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Key {
    pub start: Position,
    /// Where the key ends, or `None` for the end of the line.  With no characters that is where
    /// the last of the fields ends, before the separator.
    pub end: Option<Position>,
    pub rules: Rules,
}

/// The order that the arguments of `sort` ask for.
#[derive(Default, PartialEq, Debug)]
pub struct Order {
    /// What is between two fields, or `None` for white space.
    pub separator: Option<char>,
    /// The keys, the first of which counts most.
    pub keys: Vec<Key>,
    /// Lines whose keys are equal are in the reverse order of their bytes.
    pub reverse: bool,
}

/// A line, and the part of it that the first key is, which is found only once.
#[derive(Clone, Copy)]
pub struct Line<'a> {
    pub bytes: &'a [u8],
    pub first: &'a [u8],
}

impl Order {
    /// Where the first key is in `line`.
    pub fn first(&self, line: &[u8]) -> Range<usize> {
        self.keys.first().map_or(0..0, |key| self.range(line, key))
    }

    /// The order by the keys alone.
    pub fn compare_keys(&self, one: &Line, other: &Line) -> Ordering {
        let Some((first, later)) = self.keys.split_first() else { return Ordering::Equal };
        let mut order = first.rules.compare(one.first, other.first);
        for key in later {
            if order.is_ne() {
                break;
            }
            let [one, other] = [one, other].map(|line| &line.bytes[self.range(line.bytes, key)]);
            order = key.rules.compare(one, other);
        }
        order
    }

    /// The order by the keys, and then by all bytes.
    pub fn compare(&self, one: &Line, other: &Line) -> Ordering {
        self.compare_keys(one, other).then_with(|| {
            let order = one.bytes.cmp(other.bytes);
            if self.reverse { order.reverse() } else { order }
        })
    }

    /// Where `key` is in `line`.
    fn range(&self, line: &[u8], key: &Key) -> Range<usize> {
        let start = self.place(line, &key.start);
        let end = match &key.end {
            None => line.len(),
            Some(end) if end.characters == 0 => skip_fields(line, end.fields, self.separator).0,
            Some(end) => self.place(line, end),
        };
        start.min(end)..end
    }

    fn place(&self, line: &[u8], position: &Position) -> usize {
        let mut at = skip_fields(line, position.fields, self.separator).1;
        if position.skips_blanks {
            at += blanks(&line[at..]);
        }
        at + length_of(&line[at..], position.characters)
    }
}

/// Where the first `count` fields of `line` end, and where the next one starts.  White space
/// before a field is part of it when there is no `separator`.
pub fn skip_fields(line: &[u8], count: usize, separator: Option<char>) -> (usize, usize) {
    let mut bytes = [0; 4];
    let separator = separator.map(|separator| separator.encode_utf8(&mut bytes).as_bytes());
    let (mut end, mut start) = (0, 0);
    for _ in 0..count {
        let rest = &line[start..];
        let (len, gap) = match separator {
            None => {
                let blanks = blanks(rest);
                (blanks + rest[blanks..].iter().take_while(|byte| !is_blank(byte)).count(), 0)
            }
            Some(separator) => match find(rest, separator) {
                Some(at) => (at, separator.len()),
                None => (rest.len(), 0),
            },
        };
        end = start + len;
        start = end + gap;
        if end == line.len() {
            break;
        }
    }
    (end, start)
}

/// Where `character` first is in `bytes`.
fn find(bytes: &[u8], character: &[u8]) -> Option<usize> {
    match character {
        [byte] => bytes.iter().position(|other| other == byte),
        _ => bytes.windows(character.len()).position(|part| part == character),
    }
}
