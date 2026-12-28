//! Plan 9's `wc`: `wc [ -lwrbc ] [file ...]` counts lines, words, runes,
//! broken UTF codes and bytes in each file, or in standard input when none is
//! named.  It prints one line per file: each count the flags ask for, in the
//! order lines, words, runes, broken, bytes, each right-aligned in 7 columns
//! and followed by a space, then the name, and no name for standard input.
//! With more than one file a last line carries the sums and the name `total`.
//! An operand that cannot be read is reported and the next gets its turn, and
//! the exit status is the last error reported.
//!
//! Runes and broken codes follow the UTF-8 grammar `core::str` decodes by: a
//! byte sequence that is not valid UTF-8 is one broken code, and one rune for
//! each byte that cannot start or continue a valid sequence.  A word is a
//! maximal string delimited by spaces, tabs or newlines.  The bytes come by
//! blocks, and a word and a UTF-8 sequence may span two of them.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, Input, Output};

/// The program's main: the runtime's `_start` calls it.  The exit status is
/// the last error reported, of an operand that could not be opened or read.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut want = Want::none();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'l' => want.lines = true,
            'w' => want.words = true,
            'r' => want.runes = true,
            'b' => want.broken = true,
            'c' => want.bytes = true,
            _ => libr9::usage("wc [ -lwrbc ] [file ...]"),
        }
    }
    if want.empty() {
        want = Want { lines: true, words: true, bytes: true, ..Want::none() };
    }
    let operands: Vec<&str> = flags.operands().collect();
    let summed = operands.len() > 1;
    let mut out = Output::stdout();
    let mut totals = Counts::default();
    libr9::each_input(operands.iter().copied(), |name, mut input| {
        let counts = count(&mut input)?;
        print(&mut out, want, &counts, name);
        totals.add(counts);
        Ok(())
    });
    if summed {
        print(&mut out, want, &totals, "total");
    }
}

/// What the flags asked to count: lines, words, runes, broken UTF codes,
/// bytes.  With no flag, lines, words and bytes.
#[derive(Clone, Copy)]
struct Want {
    lines: bool,
    words: bool,
    runes: bool,
    broken: bool,
    bytes: bool,
}

impl Want {
    /// No count asked for.
    const fn none() -> Want {
        Want { lines: false, words: false, runes: false, broken: false, bytes: false }
    }

    /// Whether no count was asked for.
    const fn empty(&self) -> bool {
        !self.lines && !self.words && !self.runes && !self.broken && !self.bytes
    }
}

/// The counts of one file, or of the sums: lines, words, runes, broken UTF
/// codes, bytes.
#[derive(Clone, Copy, Default)]
struct Counts {
    lines: usize,
    words: usize,
    runes: usize,
    broken: usize,
    bytes: usize,
}

impl Counts {
    /// The counts with `more` added to each of them.
    fn add(&mut self, more: Counts) {
        self.lines += more.lines;
        self.words += more.words;
        self.runes += more.runes;
        self.broken += more.broken;
        self.bytes += more.bytes;
    }
}

/// The UTF-8 decoder between bytes: the continuation bytes the sequence in
/// hand still needs, and the range the next byte must lie in for the sequence
/// to go on.  A byte outside that range ends the sequence with it broken, and
/// the byte is read again as the start of a new one.
#[derive(Default)]
struct Utf8 {
    left: usize,
    low: u8,
    high: u8,
}

impl Utf8 {
    /// Feed `byte` to the decoder and return the runes and broken codes it
    /// brings the count to.  A byte that can neither start nor continue a
    /// valid sequence, and a sequence that a byte breaks off before it can
    /// finish, each stand as one broken code and one rune; the byte that
    /// breaks a sequence off is read again as the start of a new one, and a
    /// sequence that gathers all its continuation bytes is one rune.
    fn step(&mut self, byte: u8) -> (usize, usize) {
        if self.left > 0 {
            if byte < self.low || byte > self.high {
                self.left = 0;
                let (runes, broken) = self.fresh(byte);
                return (runes + 1, broken + 1);
            }
            self.left -= 1;
            self.low = 0x80;
            self.high = 0xbf;
            if self.left == 0 {
                return (1, 0);
            }
            return (0, 0);
        }
        self.fresh(byte)
    }

    /// Take `byte` where no sequence is in hand: a rune of its own, the start
    /// of a sequence, or a byte that cannot start a valid sequence and so
    /// stands as one broken code and one rune.
    fn fresh(&mut self, byte: u8) -> (usize, usize) {
        match byte {
            0x00..=0x7f => (1, 0),
            0xc2..=0xdf => self.start(1, 0x80, 0xbf),
            0xe0 => self.start(2, 0xa0, 0xbf),
            0xe1..=0xec | 0xee..=0xef => self.start(2, 0x80, 0xbf),
            0xed => self.start(2, 0x80, 0x9f),
            0xf0 => self.start(3, 0x90, 0xbf),
            0xf1..=0xf3 => self.start(3, 0x80, 0xbf),
            0xf4 => self.start(3, 0x80, 0x8f),
            _ => (1, 1),
        }
    }

    /// Begin a sequence that needs `left` continuation bytes, the next of
    /// which must lie in `low..=high`.
    const fn start(&mut self, left: usize, low: u8, high: u8) -> (usize, usize) {
        self.left = left;
        self.low = low;
        self.high = high;
        (0, 0)
    }
}

/// Count the lines, words, runes, broken UTF codes and bytes of `input`.
fn count(input: &mut Input) -> Result<Counts, Error> {
    let mut counts = Counts::default();
    let mut utf8 = Utf8::default();
    let mut in_word = false;
    while let Some(block) = input.block()? {
        for &byte in block {
            counts.bytes += 1;
            if byte == b'\n' {
                counts.lines += 1;
            }
            if byte == b' ' || byte == b'\t' || byte == b'\n' {
                if in_word {
                    counts.words += 1;
                    in_word = false;
                }
            } else {
                in_word = true;
            }
            let (runes, broken) = utf8.step(byte);
            counts.runes += runes;
            counts.broken += broken;
        }
    }
    if in_word {
        counts.words += 1;
    }
    if utf8.left > 0 {
        counts.runes += 1;
        counts.broken += 1;
    }
    Ok(counts)
}

/// Print the line of the counts for `name`: each count asked for, in the
/// order lines, words, runes, broken, bytes, right-aligned in 7 columns and
/// followed by a space, then the name, which standard input has none of.
fn print(out: &mut Output, want: Want, counts: &Counts, name: &str) {
    if want.lines {
        write!(out, "{:>7} ", counts.lines);
    }
    if want.words {
        write!(out, "{:>7} ", counts.words);
    }
    if want.runes {
        write!(out, "{:>7} ", counts.runes);
    }
    if want.broken {
        write!(out, "{:>7} ", counts.broken);
    }
    if want.bytes {
        write!(out, "{:>7} ", counts.bytes);
    }
    if !name.is_empty() {
        write!(out, "{name}");
    }
    writeln!(out);
}
