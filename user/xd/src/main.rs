//! Plan 9's `xd`: `xd [-u] [-r] [-s] [-a{odx}] [-c|-R|-{1248bwlv}{odx}] ... [file ...]` prints the bytes of the files, or of standard input,
//! 16 on a line after their address, and once for each format: as numbers of 1, 2, 4 or 8 bytes in octal, decimal or
//! hexadecimal, as characters with `-c`, or as runes with `-R`.
//!
//! - `-a` is how the address is written.
//! - `-r` prints one `*` for lines that are the same as the one before.
//! - `-s` reverses the bytes in each group of 4.
//! - `-u` writes each line at once.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{string::String, vec::Vec};

use libr9::{Error, Input, Output};
use tools::dump::{Dump, Options};

/// How much is read of a block before its lines are written.
const LINE: usize = 16;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let Some((options, files)) = Options::parse(libr9::args().skip(1)) else {
        libr9::usage("xd [-u] [-r] [-s] [-a{odx}] [-c|-R|-{1248bwlv}{odx}] ... [file ...]")
    };
    let files: Vec<&str> = files.collect();
    let mut out = Output::stdout();
    libr9::each_input(files.iter().copied(), |name, mut input| {
        if files.len() > 1 {
            writeln!(out, "{name}");
        }
        print(&mut input, &options, &mut out)
    });
}

fn print(input: &mut Input, options: &Options, out: &mut Output) -> Result<(), Error> {
    let mut dump = Dump::new(options);
    let mut text = String::new();
    let end = loop {
        let block = match input.block() {
            Ok(Some(block)) => block,
            Ok(None) => break Ok(()),
            Err(err) => break Err(err),
        };
        for piece in block.chunks(LINE) {
            let _ = dump.push(piece, &mut text);
            out.write(text.as_bytes());
            text.clear();
            if options.is_unbuffered {
                out.flush();
            }
        }
    };
    let _ = dump.finish(&mut text);
    out.write(text.as_bytes());
    end
}
