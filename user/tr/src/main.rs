//! Plan 9's `tr`: `tr [-cds] [string1 [string2]]` copies standard input, with each character of
//! `string1` replaced by the one in its place in `string2`, or by the last one there.  `-c` is for all
//! characters that aren't in `string1`, `-d` deletes them, and `-s` leaves one of a run of the
//! same one of `string2`.  The `tools` crate has how the strings are written.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, Input, Output};
use tools::tr::{self, Translator};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let translator = tr::parse(libr9::args().skip(1));
    let translator = translator.unwrap_or_else(|| libr9::usage("tr [-cds] [string1 [string2]]"));
    copy(translator).unwrap_or_else(|err| libr9::fail("stdin", err));
}

fn copy(mut translator: Translator) -> Result<(), Error> {
    let (mut input, mut out) = (Input::stdin(), Output::stdout());
    let mut text = Vec::new();
    while let Some(block) = input.block()? {
        translator.push(block, &mut text)?;
        out.write(&text);
        text.clear();
    }
    translator.finish(&mut text);
    out.write(&text);
    Ok(())
}
