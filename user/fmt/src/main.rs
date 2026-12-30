//! Plan 9's `fmt`: `fmt [-j] [-l n] [-w n] [-i n] [file ...]` copies the files, or standard input, with
//! the lines filled up to 70 characters, or `n` with `-l` or `-w`.  `-i` indents all by `n` more, and
//! `-j` only folds long lines and joins none.  A tab is as wide as `$tabstop` says, or 8.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, Input, Output, report};
use tools::fmt::{Filler, Options};

/// The length of a line without a flag.
const LENGTH: usize = 70;

/// How far apart tab stops are, and how far they can be.
const TAB: usize = 8;
const TAB_MAX: usize = 1000;

/// The largest number that a flag can have.
const NUMBER_MAX: usize = 1_000_000;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let (mut length, mut indent, mut joins) = (LENGTH, 0, true);
    let mut flags = libr9::flags();
    while let Some(flag) = flags.next_flag() {
        let mut number = || {
            let number = flags.value().and_then(|value| value.parse().ok());
            number.filter(|&number| number <= NUMBER_MAX).unwrap_or_else(|| usage())
        };
        match flag {
            'l' | 'w' => length = number(),
            'i' => indent = number(),
            'j' => joins = false,
            _ => usage(),
        }
    }
    if length == 0 {
        usage();
    }
    let tab = tab();
    let mut out = Output::stdout();
    let mut names = flags.operands().peekable();
    if names.peek().is_none() {
        let filler = Filler::new(Options { length, indent, joins, tab });
        fill(Input::stdin(), filler, &mut out).unwrap_or_else(|err| libr9::fail("stdin", err));
    }
    let mut is_first = true;
    let mut status = None;
    for name in names {
        let filler = Filler::new(Options { length, indent, joins, tab });
        let done = Input::open(name).and_then(|input| {
            if !core::mem::take(&mut is_first) {
                out.write(b"\n");
            }
            fill(input, filler, &mut out)
        });
        if let Err(err) = done {
            report(name, err);
            status = Some(err);
        }
    }
    if let Some(err) = status {
        libr9::exits(err.as_str());
    }
}

fn usage() -> ! {
    libr9::usage("fmt [-j] [-l n] [-w n] [-i n] [file ...]")
}

/// How far apart `$tabstop` says that tab stops are.
fn tab() -> usize {
    let mut value = [0; 8];
    let value = libr9::getenv("tabstop", &mut value).ok();
    let value = value.and_then(|value| core::str::from_utf8(value).ok());
    let tab = value.and_then(|value| value.trim_end_matches('\0').parse().ok());
    tab.filter(|tab| (1..=TAB_MAX).contains(tab)).unwrap_or(TAB)
}

fn fill(mut input: Input, mut filler: Filler, out: &mut Output) -> Result<(), Error> {
    let mut filled = Vec::new();
    while let Some(line) = input.line()? {
        filler.add(line, &mut filled)?;
        out.write(&filled);
        filled.clear();
    }
    filler.end(&mut filled)?;
    out.write(&filled);
    Ok(())
}
