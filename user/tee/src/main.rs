//! Plan 9's `tee`: `tee [-i] [-a] [file ...]` copies standard input to standard output and
//! to each file, which is emptied first, or with `-a` written to after what it holds.  With
//! `-i` an `interrupt` does not end it.
//!
//! A file that can't be opened or written is reported, and gets no more while the others
//! go on.  The same goes for standard output, except that a pipe nobody reads any more ends
//! the program, as its note does.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, File};

/// The permissions of a file that is made.
const PERMS: u32 = 0o666;

/// The bytes one read asks for.
const BLOCK: usize = 8192;

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut appends = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'a' => appends = true,
            'i' => drop(libr9::on_note(|note| note == "interrupt")),
            _ => libr9::usage("tee [-i] [-a] [file ...]"),
        }
    }
    let mut outputs = Vec::from([("stdout", File::stdout())]);
    for path in flags.operands() {
        match open(path, appends) {
            Ok(file) => outputs.push((path, file)),
            Err(err) => libr9::report(path, err),
        }
    }
    copy(&mut outputs).unwrap_or_else(|err| libr9::report("stdin", err));
}

/// Open `path` to write to, and again when an ignored `interrupt` came between.
fn open(path: &str, appends: bool) -> Result<File, Error> {
    loop {
        let opened = if appends {
            File::append(path, PERMS)
        } else {
            File::create(path, libr9::OWRITE, PERMS)
        };
        match opened {
            Err(err) if err.is_interrupted() => {}
            opened => return opened,
        }
    }
}

/// Copy standard input to each of `outputs`, and take out one that fails.
fn copy(outputs: &mut Vec<(&str, File)>) -> Result<(), Error> {
    let mut block = [0; BLOCK];
    loop {
        let len = match File::stdin().read(&mut block) {
            Err(err) if err.is_interrupted() => continue,
            read => read?,
        };
        if len == 0 {
            return Ok(());
        }
        outputs.retain(|(name, file)| {
            let written = file.write(&block[..len]);
            written.inspect_err(|err| libr9::report(name, *err)).is_ok()
        });
    }
}
