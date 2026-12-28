//! Plan 9's `wc`: `wc [-lwrbc] [file ...]` counts lines, words, runes, broken UTF
//! codes and bytes in each file, or in standard input when none is named.
//!
//! It prints a line for each file: the counts the flags ask for, in that order,
//! each right-aligned in 7 columns and followed by a space, then the name, which
//! standard input has none of.  With more than one file a last line has the sums
//! and the name `total`.  With no flag the counts are lines, words and bytes.
//!
//! A word is a maximal string delimited by spaces, tabs or newlines.  Each place
//! where a lossy decoding would put U+FFFD is one broken code and one rune.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, Input, Output};

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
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
            _ => libr9::usage("wc [-lwrbc] [file ...]"),
        }
    }
    if want.empty() {
        want = Want { lines: true, words: true, bytes: true, ..Want::none() };
    }
    let mut out = Output::stdout();
    let mut totals = Counts::default();
    let mut operands = 0;
    libr9::each_input(flags.operands().inspect(|_| operands += 1), |name, mut input| {
        let counts = count(&mut input)?;
        print(&mut out, want, &counts, name);
        totals.add(counts);
        Ok(())
    });
    if operands > 1 {
        print(&mut out, want, &totals, "total");
    }
}

/// Which counts to print.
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

/// The counts of one file, or the sums.
#[derive(Clone, Copy, Default)]
struct Counts {
    lines: usize,
    words: usize,
    runes: usize,
    broken: usize,
    bytes: usize,
}

impl Counts {
    /// Add each count of `more` to its own here.
    fn add(&mut self, more: Counts) {
        self.lines += more.lines;
        self.words += more.words;
        self.runes += more.runes;
        self.broken += more.broken;
        self.bytes += more.bytes;
    }
}

/// The UTF-8 decoder between bytes, which may be in different blocks: how many
/// continuation bytes the sequence in hand still needs, and the range the next
/// must lie in.  A byte outside it breaks the sequence off and starts afresh.
#[derive(Default)]
struct Utf8 {
    left: usize,
    low: u8,
    high: u8,
}

impl Utf8 {
    /// Take `byte`, and return the runes and the broken codes it completes.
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

    /// [`step`](Utf8::step) with no sequence in hand.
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

/// Count what `input` holds, to its end.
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

/// Print the line of `name`.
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
