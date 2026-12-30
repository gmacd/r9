//! Plan 9's `join`: `join [-a n] [-v n] [-e s] [-1 m] [-2 m] [-o list] [-t c] file1 file2` prints a line for each pair of
//! lines that have the same join field, the first one if `-1` or `-2` doesn't say another.  The
//! files are in order by that field, and `-` is standard input.
//!
//! - `-a n` prints the lines of file `n` that have no pair too, and `-v n` only those.
//! - `-o list` has the fields to print, as in `0,1.2,2.3`, where 0 is the join field.
//! - `-e s` is printed for an empty field, and `-t c` is the character between fields.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Input, Output};
use tools::join::{self, Options};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let args: Vec<&str> = libr9::args().skip(1).collect();
    let Some((options, names)) = Options::parse(&args) else {
        libr9::usage("join [-a n] [-v n] [-e s] [-1 m] [-2 m] [-jn m] [-o list] [-t c] file1 file2")
    };
    let mut out = Output::stdout();
    let mut inputs = names.map(|name| {
        let input = Input::open_or_stdin(name).unwrap_or_else(|err| libr9::fail(name, err));
        (name, input)
    });
    let [mut first, mut second] = inputs.each_mut().map(|(name, input)| {
        |line: &mut _| input.line_into(line).unwrap_or_else(|err| libr9::fail(name, err))
    });
    let joined = join::join([&mut first, &mut second], &options, |text| out.write(text));
    joined.unwrap_or_else(|err| libr9::fail(names[1], err));
}
