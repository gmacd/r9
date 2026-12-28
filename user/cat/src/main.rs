//! Plan 9's `cat`: `cat [file ...]` copies each file, or standard input when none
//! is named, to standard output.  It stops at the first file it cannot open or
//! read, with that error as its status, as Plan 9's does.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, Input, Output};

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported, which is the one it stopped at.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        libr9::usage("cat [file ...]")
    }
    let mut out = Output::stdout();
    let mut paths = flags.operands().peekable();
    if paths.peek().is_none() {
        copy(Input::stdin(), &mut out).unwrap_or_else(|err| libr9::fail("stdin", err));
    }
    for path in paths {
        let copied = Input::open(path).and_then(|input| copy(input, &mut out));
        copied.unwrap_or_else(|err| libr9::fail(path, err));
    }
}

/// Copy `input` to its end.
fn copy(mut input: Input, out: &mut Output) -> Result<(), Error> {
    while let Some(block) = input.block()? {
        out.write(block);
    }
    Ok(())
}
