//! Plan 9's `mc`: `mc [file ...]` prints the lines of the files, or of standard input, in
//! columns for a screen of 80, which go down and then across.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{string::String, vec::Vec};

use libr9::Output;

/// The characters of a line of the screen.
const WIDTH: usize = 80;

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        libr9::usage("mc [file ...]")
    }
    let mut lines: Vec<String> = Vec::new();
    libr9::each_input(flags.operands(), |_, mut input| {
        while let Some(line) = input.line()? {
            lines.push(String::from_utf8_lossy(line).into_owned());
        }
        Ok(())
    });
    let mut out = Output::stdout();
    libr9::columns(&lines, WIDTH, |text| out.write(text.as_bytes()));
}
