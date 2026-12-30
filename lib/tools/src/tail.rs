//! `tail`: the last part of a file, or all from a place on.

use alloc::vec::Vec;

use command::Error;

use crate::append;

/// How many bytes are kept beyond what is needed before they are dropped.
const SLACK: usize = 64 * 1024;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unit {
    Lines,
    Bytes,
}

/// What the command line asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Options {
    /// Whether the count is from the beginning, of what is passed over.
    pub is_from_start: bool,
    pub count: u64,
    pub unit: Unit,
    /// Whether the last line comes first.
    pub is_reverse: bool,
    pub is_follow: bool,
}

impl Options {
    /// The options and the file of the command line `args`, or `None` when it is wrong.
    pub fn parse<'a>(args: impl Iterator<Item = &'a str>) -> Option<(Options, Option<&'a str>)> {
        let mut args = args.peekable();
        let mut place = None;
        let (mut is_reverse, mut is_follow) = (false, false);
        while let Some(arg) = args.next_if(|arg| arg.len() > 1 && arg.starts_with(['+', '-'])) {
            if arg == "--" {
                break;
            }
            let mut flags = arg[1..].chars();
            if let Some((found, rest)) = number(arg) {
                let (unit, factor, rest) = match rest.split_at_checked(1) {
                    Some(("b", rest)) => (Unit::Bytes, 1024, rest),
                    Some(("c", rest)) => (Unit::Bytes, 1, rest),
                    Some(("l", rest)) => (Unit::Lines, 1, rest),
                    _ => (Unit::Lines, 1, rest),
                };
                let found = (found.0, found.1.checked_mul(factor)?, unit);
                if place.replace(found).is_some() || !matches!(rest, "" | "r" | "f") {
                    return None;
                }
                flags = rest.chars();
            } else if arg.starts_with('+') {
                return None;
            }
            while let Some(flag) = flags.next() {
                let unit = match flag {
                    'r' => {
                        is_reverse = true;
                        continue;
                    }
                    'f' => {
                        is_follow = true;
                        continue;
                    }
                    'n' => Unit::Lines,
                    'c' => Unit::Bytes,
                    _ => return None,
                };
                let value = match flags.as_str() {
                    "" => args.next()?,
                    rest => rest,
                };
                let (found, "") = number(value)? else { return None };
                if place.replace((found.0, found.1, unit)).is_some() {
                    return None;
                }
                break;
            }
        }
        let file = args.next();
        let default = if is_reverse { u64::MAX } else { 10 };
        let (is_from_start, count, unit) = place.unwrap_or((false, default, Unit::Lines));
        let is_wrong = is_reverse && (is_from_start || is_follow || unit == Unit::Bytes);
        let options = Options { is_from_start, count, unit, is_reverse, is_follow };
        (args.next().is_none() && !is_wrong).then_some((options, file))
    }
}

/// The number that `text` starts with, whether it has a `+`, and what follows.
fn number(text: &str) -> Option<((bool, u64), &str)> {
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    let len = digits.bytes().take_while(u8::is_ascii_digit).count();
    let (number, rest) = digits.split_at(len);
    Some(((text.starts_with('+'), number.parse().ok()?), rest))
}

/// Passes over the start of a file.
pub struct Skip {
    left: u64,
    unit: Unit,
}

impl Skip {
    /// Lines are counted from 1 and bytes from 0.
    pub fn new(count: u64, unit: Unit) -> Skip {
        Skip { left: if unit == Unit::Lines { count.saturating_sub(1) } else { count }, unit }
    }

    /// What is to be printed of the next `block`.
    pub fn push<'a>(&mut self, block: &'a [u8]) -> &'a [u8] {
        if self.left == 0 {
            return block;
        }
        if self.unit == Unit::Bytes {
            let len = self.left.min(block.len() as u64);
            self.left -= len;
            return &block[len as usize..];
        }
        for (at, _) in block.iter().enumerate().filter(|&(_, &byte)| byte == b'\n') {
            self.left -= 1;
            if self.left == 0 {
                return &block[at + 1..];
            }
        }
        &[]
    }
}

/// Keeps the end of what it is given.
pub struct Keep {
    count: u64,
    unit: Unit,
    bytes: Vec<u8>,
    /// The length at which what isn't needed is dropped.
    limit: usize,
}

impl Keep {
    pub fn new(count: u64, unit: Unit) -> Keep {
        Keep { count, unit, bytes: Vec::new(), limit: SLACK }
    }

    /// Take the next `block`.
    pub fn push(&mut self, block: &[u8]) -> Result<(), Error> {
        append(&mut self.bytes, block)?;
        if self.bytes.len() >= self.limit {
            let start = self.start().unwrap_or(0);
            self.bytes.drain(..start);
            self.limit = 2 * self.bytes.len() + SLACK;
        }
        Ok(())
    }

    /// Whether there was at least as much as is wanted, so that what came before the first block
    /// makes no difference.
    pub fn is_full(&self) -> bool {
        self.start().is_some()
    }

    /// The end of the input.
    pub fn end(&self) -> &[u8] {
        &self.bytes[self.start().unwrap_or(0)..]
    }

    /// The lines of [`end`](Keep::end), without their newlines and the last one first.
    pub fn reversed(&self) -> impl Iterator<Item = &[u8]> {
        let end = self.end();
        let lines = (!end.is_empty()).then(|| without_newline(end).rsplit(|&byte| byte == b'\n'));
        lines.into_iter().flatten()
    }

    /// Where the wanted part starts, or `None` when there isn't so much.
    fn start(&self) -> Option<usize> {
        let count = usize::try_from(self.count).ok()?;
        match self.unit {
            Unit::Bytes => self.bytes.len().checked_sub(count),
            Unit::Lines if count == 0 => Some(self.bytes.len()),
            Unit::Lines => {
                let mut newlines = without_newline(&self.bytes).iter().enumerate().rev();
                let mut newlines = newlines.by_ref().filter(|&(_, &byte)| byte == b'\n');
                newlines.nth(count - 1).map(|(at, _)| at + 1)
            }
        }
    }
}

fn without_newline(text: &[u8]) -> &[u8] {
    text.strip_suffix(b"\n").unwrap_or(text)
}
