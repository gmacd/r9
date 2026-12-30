//! Plan 9's `tar`: `tar [crtx][PRTfgikmpsuvz] [value ...] [file ...]` writes files into an archive, prints what is
//! in one, or makes the files that are in one.  The [`tar`] crate has the format, the letters and
//! which names are safe.
//!
//! - `c` writes the files and what is in them, and `r` does so at the end of an archive.  A file that can't be read is
//!   reported, and so is the archive itself, which is left out.
//! - `t` prints the names and `x` makes the files, of those members that are one of the operands or below one, or of all.
//!   An operand that no member has is reported.
//! - A member that can't be made is reported and the next gets its turn.  An error in the archive, or of writing, ends the
//!   program.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod extract;
mod source;
mod write;

use alloc::vec::Vec;

use tar::{Options, Verb};

/// What the archive is called in messages when it has no path.
const UNNAMED: &str = "archive";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut args = libr9::args().skip(1);
    let Some(options) = Options::parse(&mut args) else {
        libr9::usage("tar [crtx][PRTfgikmpsuvz] [archive] [file ...]")
    };
    let files: Vec<&str> = args.collect();
    let name = options.archive.unwrap_or(UNNAMED);
    if options.is_compressed {
        libr9::fail(name, "there is no program for compressed archives".into());
    }
    let done = match options.verb {
        Verb::Create | Verb::Append => write::write(&options, &files),
        Verb::List | Verb::Extract => extract::read(&options, &files),
    };
    done.unwrap_or_else(|err| libr9::fail(name, err));
}
