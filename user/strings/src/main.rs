//! Plan 9's `strings`: `strings [-m min] [file ...]` prints each run of at least `min` characters, 6 when it
//! isn't given, that can be printed, after its offset in the file.  A line that ends with
//! three dots goes on in the next one.  With several files each has its name first.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, Input, Output};
use tools::strings::{LEAST, Strings};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut least = LEAST;
    while let Some(flag) = flags.next_flag() {
        let value = if flag == 'm' { flags.value() } else { None };
        let number = value.and_then(|value| value.parse().ok());
        least = number.filter(|&number| number > 0).unwrap_or_else(|| usage());
    }
    let files: Vec<&str> = flags.operands().collect();
    let mut out = Output::stdout();
    libr9::each_input(files.iter().copied(), |name, mut input| {
        if files.len() > 1 {
            writeln!(out, "{name}:");
        }
        print(&mut input, least, &mut out)
    });
}

fn usage() -> ! {
    libr9::usage("strings [-m min] [file ...]")
}

fn print(input: &mut Input, least: usize, out: &mut Output) -> Result<(), Error> {
    let mut strings = Strings::new(least);
    let mut write = |at: u64, text: &str, is_longer: bool| {
        writeln!(out, "{at:8}: {text}{}", if is_longer { "..." } else { "" });
    };
    let end = loop {
        match input.block() {
            Ok(Some(block)) => strings.push(block, &mut write)?,
            Ok(None) => break Ok(()),
            Err(err) => break Err(err),
        }
    };
    strings.finish(&mut write);
    end
}
