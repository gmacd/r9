//! Plan 9's `echo`: it prints its arguments after its own name,
//! separated by spaces, then a newline; `-n` as the first argument
//! suppresses the newline.  The line goes out in one write when it fits in the
//! buffer of an [`Output`], since a file such as one in `/srv` takes each write
//! for a message of its own.  With nothing to print it writes nothing, which is a message to some.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{File, Output};

/// The program's main: the runtime's `_start` calls it.  `-n` is no flag anywhere
/// but first, and there are no others, so the arguments are read as they are.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut out = Output::stdout();
    let mut args = libr9::args().skip(1).peekable();
    let newline = args.next_if_eq(&"-n").is_none();
    let mut is_empty = true;
    for (i, arg) in args.enumerate() {
        if i > 0 {
            out.write(b" ");
        }
        out.write(arg.as_bytes());
        is_empty = is_empty && i == 0 && arg.is_empty();
    }
    if newline {
        out.write(b"\n");
    } else if is_empty && let Err(err) = File::stdout().write_nothing() {
        libr9::report("standard output", err);
    }
}
