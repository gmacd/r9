//! Plan 9's `uniq`: `uniq [-udc] [-num] [+num] [file]` copies the lines of the file, or of
//! standard input, but only the first of adjacent lines that are equal.
//!
//! - `-u` writes only lines that are not repeated, and `-d` only the first of those that are.
//!   Both together are as neither.
//! - `-c` writes all, each after the number of times it came and a tab.
//! - `-num` compares lines without their first `num` fields and the spaces and tabs before each
//!   of these, and `+num` without the next `num` characters.
//!
//! A last line without a newline gets one.  When a read fails, what was read before it is
//! written all the same.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, Input, Output};
use sort::uniq::{Options, Run};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let (options, file) = Options::parse(libr9::args().skip(1))
        .unwrap_or_else(|| libr9::usage("uniq [-udc] [-num] [+num] [file]"));
    let mut out = Output::stdout();
    let mut write = |count: Option<usize>, line: &[u8]| {
        if let Some(count) = count {
            write!(out, "{count}\t");
        }
        out.write(line);
        out.write(b"\n");
    };
    libr9::each_input(file.into_iter(), |_, mut input: Input| {
        let mut run = Run::new(options);
        let copied = copy(&mut input, &mut run, &mut write);
        run.end(&mut write);
        copied
    });
}

/// Give `run` every line of `input`.
fn copy(
    input: &mut Input,
    run: &mut Run,
    mut write: impl FnMut(Option<usize>, &[u8]),
) -> Result<(), Error> {
    while let Some(line) = input.line()? {
        run.line(line, &mut write)?;
    }
    Ok(())
}
