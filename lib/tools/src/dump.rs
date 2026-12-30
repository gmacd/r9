//! `xd`: the bytes of a file as numbers and characters.

use alloc::vec::Vec;
use core::fmt::{self, Write};

/// The bytes on a line.
const GROUP: usize = 16;

/// The most bytes that a rune has after its first.
const MOST_AFTER: usize = 3;

/// The places of an address.
const ADDRESS: usize = 7;

/// How numbers are written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    Octal,
    Decimal,
    Hexadecimal,
}

impl Style {
    fn from_letter(letter: &str) -> Option<Style> {
        Some(match letter {
            "o" => Style::Octal,
            "d" => Style::Decimal,
            "x" => Style::Hexadecimal,
            _ => return None,
        })
    }

    /// Write `number` with zeros or blanks up to `width` places.
    fn print(self, out: &mut dyn Write, number: u64, width: usize, is_blank: bool) -> fmt::Result {
        match (self, is_blank) {
            (Style::Octal, false) => write!(out, "{number:0width$o}"),
            (Style::Octal, true) => write!(out, "{number:width$o}"),
            (Style::Decimal, false) => write!(out, "{number:0width$}"),
            (Style::Decimal, true) => write!(out, "{number:width$}"),
            (Style::Hexadecimal, false) => write!(out, "{number:0width$x}"),
            (Style::Hexadecimal, true) => write!(out, "{number:width$x}"),
        }
    }

    /// The places of the largest number of `len` bytes.
    const fn width(self, len: usize) -> usize {
        match self {
            Style::Octal => (8 * len).div_ceil(3),
            Style::Decimal => match len {
                1 => 3,
                2 => 5,
                4 => 10,
                _ => 20,
            },
            Style::Hexadecimal => 2 * len,
        }
    }
}

/// What a line shows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Format {
    /// Numbers of so many bytes.
    Numbers(usize, Style),
    Ascii,
    Runes,
}

/// What the command line asks for.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Options {
    pub formats: Vec<Format>,
    pub address: Style,
    /// Whether the bytes in each group of 4 are reversed.
    pub is_swapped: bool,
    /// Whether equal lines are left out.
    pub is_short: bool,
    /// Whether each line is written at once.
    pub is_unbuffered: bool,
}

impl Options {
    /// The options and the files of the command line `args`, or `None` when it is wrong.
    pub fn parse<'a, I: Iterator<Item = &'a str>>(
        args: I,
    ) -> Option<(Options, impl Iterator<Item = &'a str>)> {
        let mut options = Options {
            formats: Vec::new(),
            address: Style::Hexadecimal,
            is_swapped: false,
            is_short: false,
            is_unbuffered: false,
        };
        let mut args = args.peekable();
        while let Some(arg) = args.next_if(|arg| arg.len() > 1 && arg.starts_with('-')) {
            let format = match &arg[1..] {
                "-" => break,
                "s" => {
                    options.is_swapped = true;
                    continue;
                }
                "r" => {
                    options.is_short = true;
                    continue;
                }
                "u" => {
                    options.is_unbuffered = true;
                    continue;
                }
                "c" => Format::Ascii,
                "R" => Format::Runes,
                flag => {
                    if let Some(letter) = flag.strip_prefix('a') {
                        options.address = Style::from_letter(letter)?;
                        continue;
                    }
                    let (size, style) = match flag.as_bytes()[0] {
                        b'1' | b'b' => (1, &flag[1..]),
                        b'2' | b'w' => (2, &flag[1..]),
                        b'4' | b'l' => (4, &flag[1..]),
                        b'8' | b'v' => (8, &flag[1..]),
                        _ => (4, flag),
                    };
                    let style = if style.is_empty() { "x" } else { style };
                    Format::Numbers(size, Style::from_letter(style)?)
                }
            };
            options.formats.push(format);
        }
        if options.formats.is_empty() {
            options.formats.push(Format::Numbers(4, Style::Hexadecimal));
        }
        Some((options, args))
    }
}

/// Takes what is not printed, of a line whose last rune still counts.
struct Nowhere;

impl Write for Nowhere {
    fn write_str(&mut self, _text: &str) -> fmt::Result {
        Ok(())
    }
}

/// Prints the dump of one file.
pub struct Dump<'a> {
    options: &'a Options,
    /// Where the bytes held start in the file.
    at: u64,
    held: [u8; GROUP + MOST_AFTER],
    len: usize,
    /// How many of the held bytes belong to a rune of the line before.
    shown: usize,
    last: Option<[u8; GROUP]>,
    /// Whether the last lines were left out.
    is_pausing: bool,
}

impl<'a> Dump<'a> {
    pub fn new(options: &'a Options) -> Dump<'a> {
        Dump {
            options,
            at: 0,
            held: [0; GROUP + MOST_AFTER],
            len: 0,
            shown: 0,
            last: None,
            is_pausing: false,
        }
    }

    /// Print what `block` completes.  A line comes once there are 3 bytes after it, as they may be of
    /// its last rune, or at once when `-R` isn't among the formats.
    pub fn push(&mut self, mut block: &[u8], out: &mut dyn Write) -> fmt::Result {
        let has_runes = self.options.formats.contains(&Format::Runes);
        let needed = if has_runes { GROUP + MOST_AFTER } else { GROUP };
        while !block.is_empty() {
            let (now, later) = block.split_at(block.len().min(needed - self.len));
            self.held[self.len..self.len + now.len()].copy_from_slice(now);
            self.len += now.len();
            block = later;
            if self.len == needed {
                self.group(out)?;
            }
        }
        Ok(())
    }

    /// Print the last lines.
    pub fn finish(&mut self, out: &mut dyn Write) -> fmt::Result {
        while self.len > 0 {
            self.group(out)?;
        }
        self.options.address.print(out, self.at, ADDRESS, false)?;
        out.write_str("\n")
    }

    /// Print the first bytes held, as many as there are for a line, and drop them.
    fn group(&mut self, out: &mut dyn Write) -> fmt::Result {
        let len = self.len.min(GROUP);
        let mut bytes = [0; GROUP + MOST_AFTER];
        bytes[..self.len].copy_from_slice(&self.held[..self.len]);
        let group: [u8; GROUP] = core::array::from_fn(|at| bytes[at]);
        let is_same = len == GROUP && self.options.is_short && self.last == Some(group);
        if is_same && !self.is_pausing {
            out.write_str("*\n")?;
        }
        let mut nowhere = Nowhere;
        let shown = self.lines(&mut bytes, len, if is_same { &mut nowhere } else { out })?;
        self.is_pausing = is_same;
        self.last = Some(group);
        self.shown = shown;
        self.held.copy_within(len..self.len, 0);
        self.len -= len;
        self.at += len as u64;
        Ok(())
    }

    /// Print a line for each format of the first `len` of `bytes`, and return how many bytes
    /// after them belong to the last rune.
    fn lines(
        &self,
        bytes: &mut [u8; GROUP + MOST_AFTER],
        mut len: usize,
        out: &mut dyn Write,
    ) -> Result<usize, fmt::Error> {
        let mut end = self.len;
        if self.options.is_swapped {
            bytes[len..].fill(0);
            len = len.next_multiple_of(4);
            end = len;
            bytes[..len].as_chunks_mut::<4>().0.iter_mut().for_each(|four| four.reverse());
        }
        let mut shown = 0;
        for (n, &format) in self.options.formats.iter().enumerate() {
            self.options.address.print(out, self.at, ADDRESS, n > 0)?;
            out.write_str(" ")?;
            match format {
                Format::Numbers(size, style) => {
                    for unit in bytes[..len.next_multiple_of(size)].chunks(size) {
                        let number = unit.iter().fold(0, |n, &byte| n << 8 | u64::from(byte));
                        out.write_str(" ")?;
                        style.print(out, number, style.width(size), false)?;
                    }
                }
                Format::Ascii => bytes[..len].iter().try_for_each(|&byte| ascii(out, byte))?,
                Format::Runes => shown = self.runes(&bytes[..end], len, out)?,
            }
            out.write_str("\n")?;
        }
        Ok(shown)
    }

    /// Print the runes that start in the first `len` of `bytes`, and return how many bytes the
    /// last one has after those.
    fn runes(&self, bytes: &[u8], len: usize, out: &mut dyn Write) -> Result<usize, fmt::Error> {
        let mut at = if self.options.is_swapped { 0 } else { self.shown.min(len) };
        write!(out, "{:1$}", "", 3 * at)?;
        while at < len {
            let (rune, rune_len) = regexp::decode(&bytes[at..]).unwrap_or((0, 1));
            match char::from_u32(rune).filter(|rune| rune_len > 1 && !rune.is_control()) {
                Some(rune) => {
                    write!(out, "  {rune}{:1$}", "", 3 * (rune_len.min(len - at) - 1))?;
                    at += rune_len;
                }
                None => {
                    ascii(out, bytes[at])?;
                    at += 1;
                }
            }
        }
        Ok(at - len)
    }
}

/// Print a byte in three places, as a character if it is one of ASCII.
fn ascii(out: &mut dyn Write, byte: u8) -> fmt::Result {
    match byte {
        b'\t' => out.write_str(" \\t"),
        b'\r' => out.write_str(" \\r"),
        b'\n' => out.write_str(" \\n"),
        0x08 => out.write_str(" \\b"),
        b' '..=b'~' => write!(out, "  {}", char::from(byte)),
        _ => write!(out, " {byte:02x}"),
    }
}
