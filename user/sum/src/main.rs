//! Plan 9's `sum`: `sum [-5r] [file ...]` prints a checksum, the length and the name of each file, or of
//! standard input, which has no name.  The checksum is one of 32 bits, with `-r` that of System V's `sum -r`, and
//! with `-5` that of its `sum`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::Output;
use tools::sum::{Algorithm, Sum};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut algorithm = Algorithm::Crc;
    while let Some(flag) = flags.next_flag() {
        algorithm = match flag {
            '5' => Algorithm::Adding,
            'r' => Algorithm::Rotating,
            _ => libr9::usage("sum [-5r] [file ...]"),
        };
    }
    let mut out = Output::stdout();
    libr9::each_input(flags.operands(), |name, mut input| {
        let mut sum = Sum::new(algorithm);
        while let Some(block) = input.block()? {
            sum.push(block);
        }
        writeln!(out, "{sum}{}{name}", if name.is_empty() { "" } else { " " });
        Ok(())
    });
}
