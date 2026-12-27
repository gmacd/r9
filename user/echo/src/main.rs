//! Plan 9's `echo`: it prints its arguments after its own name,
//! separated by spaces, then a newline; `-n` as the first argument
//! suppresses the newline.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The program's main: the runtime's `_start` calls it.  It prints the
/// arguments after the first, space-separated, then a newline — or, when
/// the first argument is `-n`, the arguments without the newline.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut args = libr9::args();
    args.next();
    let mut newline = true;
    match args.next() {
        Some("-n") => newline = false,
        Some(first) => libr9::print!("{first}"),
        None => {}
    }
    for arg in args {
        libr9::print!(" {arg}");
    }
    if newline {
        libr9::println!();
    }
}
