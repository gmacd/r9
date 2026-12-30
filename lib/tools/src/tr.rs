//! `tr`: characters replaced, deleted and squeezed.

use alloc::vec::Vec;
use core::iter::Peekable;
use core::str::Chars;

use command::{ERR_NOMEM, Error, Flags};

use crate::runes::Decoder;

/// The numbers that are no characters.
const SURROGATES: (u32, u32) = (0xd800, 0xdfff);

/// The characters whose replacement is worked out once.
const KNOWN: usize = 256;

/// What the command line `args` asks for, or `None` when it is wrong.
pub fn parse<'a>(args: impl Iterator<Item = &'a str>) -> Option<Translator> {
    let mut flags = Flags::new(args);
    let (mut is_complement, mut is_deleting, mut is_squeezing) = (false, false, false);
    while let Some(flag) = flags.next_flag() {
        match flag {
            'c' => is_complement = true,
            'd' => is_deleting = true,
            's' => is_squeezing = true,
            _ => return None,
        }
    }
    let mut operands = flags.operands();
    let from = Runes::parse(operands.next()?)?;
    let to = operands.next().map(Runes::parse);
    if operands.next().is_some() || to.is_some() != (is_squeezing || !is_deleting) {
        return None;
    }
    let to = to.unwrap_or(Some(Runes::default()))?;
    if !is_deleting && to.ranges.is_empty() && (is_complement || !from.ranges.is_empty()) {
        return None;
    }
    Some(Translator::new(from, to, is_complement, is_deleting, is_squeezing))
}

/// The characters of a string, in their order, as ranges.
#[derive(Default)]
struct Runes {
    ranges: Vec<(u32, u32)>,
}

impl Runes {
    fn parse(text: &str) -> Option<Runes> {
        let mut runes = Runes::default();
        let mut text = text.chars().peekable();
        let mut last = None;
        while let Some(&next) = text.peek() {
            let is_range = next == '-' && last.is_some() && text.clone().nth(1).is_some();
            if is_range {
                text.next();
            }
            let rune = character(&mut text)?;
            match last {
                Some(last) if is_range && rune <= last => continue,
                Some(last) if is_range => runes.add(last + 1, rune),
                _ => runes.add(rune, rune),
            }
            last = Some(rune);
        }
        Some(runes)
    }

    /// Add those from `first` to `last` that are characters.
    fn add(&mut self, first: u32, last: u32) {
        let below = (first, last.min(SURROGATES.0 - 1));
        let above = (first.max(SURROGATES.1 + 1), last);
        self.ranges.extend([below, above].into_iter().filter(|range| range.0 <= range.1));
    }

    fn has(&self, rune: u32) -> bool {
        self.place(rune).is_some()
    }

    /// Where `rune` is first.
    fn place(&self, rune: u32) -> Option<u32> {
        let mut before = 0;
        for &(first, last) in &self.ranges {
            if (first..=last).contains(&rune) {
                return Some(before + rune - first);
            }
            before += last - first + 1;
        }
        None
    }

    /// The character in `place`, or the last one when it has fewer.
    fn at(&self, mut place: u32) -> Option<u32> {
        for &(first, last) in &self.ranges {
            if place <= last - first {
                return Some(first + place);
            }
            place -= last - first + 1;
        }
        self.ranges.last().map(|range| range.1)
    }

    /// The ranges in ascending order, no two of which overlap, with those that are no characters.
    fn merged(&self) -> Vec<(u32, u32)> {
        let mut ranges = self.ranges.clone();
        ranges.push(SURROGATES);
        ranges.sort_unstable();
        ranges.dedup_by(|next, range| {
            let is_joined = next.0 <= range.1;
            if is_joined {
                range.1 = range.1.max(next.1);
            }
            is_joined
        });
        ranges
    }
}

/// The next character of `text`, which may be written with a `\`.  `None` when its number is that
/// of none.
fn character(text: &mut Peekable<Chars>) -> Option<u32> {
    let first = text.next()?;
    if first != '\\' {
        return Some(first.into());
    }
    let (radix, most) = match text.peek().copied() {
        None => return Some('\\'.into()),
        Some('0'..='7') => (8, 3),
        Some('x') if text.clone().nth(1).is_some_and(|digit| digit.is_ascii_hexdigit()) => {
            text.next();
            (16, 6)
        }
        Some(_) => return text.next().map(u32::from),
    };
    let mut number = 0;
    for _ in 0..most {
        let Some(digit) = text.peek().and_then(|digit| digit.to_digit(radix)) else { break };
        text.next();
        number = number * radix + digit;
    }
    char::from_u32(number).map(u32::from)
}

/// Does to its input what the command line asked for.
pub struct Translator {
    from: Runes,
    to: Runes,
    /// The characters of `from`, when it is all others that are meant.
    not_from: Option<Vec<(u32, u32)>>,
    is_deleting: bool,
    is_squeezing: bool,
    known: [Option<u32>; KNOWN],
    decoder: Decoder,
    /// The last character that was written.
    last: Option<u32>,
}

impl Translator {
    fn new(
        from: Runes,
        to: Runes,
        is_complement: bool,
        is_deleting: bool,
        is_squeezing: bool,
    ) -> Translator {
        let mut translator = Translator {
            not_from: is_complement.then(|| from.merged()),
            from,
            to,
            is_deleting,
            is_squeezing,
            known: [None; KNOWN],
            decoder: Decoder::default(),
            last: None,
        };
        translator.known = core::array::from_fn(|rune| translator.become_of(rune as u32));
        translator
    }

    /// What becomes of `rune`, which is nothing when it is deleted.
    fn become_of(&self, rune: u32) -> Option<u32> {
        let place = match &self.not_from {
            None => self.from.place(rune),
            Some(ranges) => place_outside(ranges, rune),
        };
        match place {
            None => Some(rune),
            Some(_) if self.is_deleting => None,
            Some(place) => self.to.at(place),
        }
    }

    /// Add to `out` what becomes of `block`.
    pub fn push(&mut self, block: &[u8], out: &mut Vec<u8>) -> Result<(), Error> {
        let mut decoder = core::mem::take(&mut self.decoder);
        out.try_reserve(4 * (block.len() + 4)).map_err(|_| ERR_NOMEM)?;
        decoder.push(block, |rune, bytes| self.rune(rune, bytes, out));
        self.decoder = decoder;
        Ok(())
    }

    /// Add what becomes of the bytes of a rune that the input ended in.
    pub fn finish(&mut self, out: &mut Vec<u8>) {
        core::mem::take(&mut self.decoder).finish(|rune, bytes| self.rune(rune, bytes, out));
    }

    fn rune(&mut self, rune: Option<char>, bytes: &[u8], out: &mut Vec<u8>) {
        let rune = u32::from(rune.unwrap_or(char::REPLACEMENT_CHARACTER));
        let known = self.known.get(rune as usize).copied();
        let Some(new) = known.unwrap_or_else(|| self.become_of(rune)) else { return };
        if self.is_squeezing && self.last == Some(new) && self.to.has(new) {
            return;
        }
        self.last = Some(new);
        match char::from_u32(new) {
            Some(new) if u32::from(new) != rune => {
                out.extend_from_slice(new.encode_utf8(&mut [0; 4]).as_bytes());
            }
            _ => out.extend_from_slice(bytes),
        }
    }
}

/// The place of `rune` among those that are in none of the ascending `ranges`.
fn place_outside(ranges: &[(u32, u32)], rune: u32) -> Option<u32> {
    let mut place = rune;
    for &(first, last) in ranges.iter().take_while(|range| range.0 <= rune) {
        if rune <= last {
            return None;
        }
        place -= last - first + 1;
    }
    Some(place)
}
