//! Plan 9's `sort`: `sort [-cmuMbdfginrw] [-t x] [-k pos1[,pos2]] [+pos1 [-pos2]] [-o output]
//! [file ...]` writes the lines of all the files, or of standard input when none is named, in
//! order.  The `sort` crate says what the order is, and how a key is given.
//!
//! - `-c` only finds out whether the one input is in order, all bytes of equal lines included,
//!   and with `-u` whether no two lines have equal keys.  If it isn't, `sort` ends with the
//!   status `out of order`, and prints the first line that is wrong as in
//!   `sort: file:3: out of order`.
//! - `-u` writes only the first line, in the order of the input, of those whose keys are equal.
//! - `-m` says that each file is in order already, and changes nothing: the lines are held in
//!   memory all the same.
//! - `-t x` has the character `x` separate fields.
//! - `-o output` writes that file, which may be one of the input.
//! - `-T dir` is for temporary files, and there are none.
//!
//! The flags and keys come before the files.  A file whose name starts with `+` and a digit
//! comes after `--`.  A last line without a newline gets one.
//!
//! Nothing is written before all is read and sorted.  An input that can't be read, or that
//! there is no memory for, ends the program.  When `output` is also read, the new one is
//! written beside it, as `output.~sort`, and takes its place when it is whole, with its
//! permissions.  When that fails the old one is as it was.  An interrupt may leave the new one
//! under that name.  Any other `output` is emptied and written.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

use libr9::{Error, File, Input, OWRITE, Output, OwnedStat, Stat, path_stat};
use sort::{Fault, Text};

/// The permissions of a file that is made.
const PERMS: u32 = 0o666;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let (command, mut files) =
        sort::parse(libr9::args().skip(1)).unwrap_or_else(|fault| match fault {
            Fault::Usage => usage(),
            Fault::Argument(arg, err) => libr9::fail(arg, err),
        });
    let first = files.next();
    if command.is_check && files.peek().is_some() {
        usage();
    }
    if let Some(path) = command.output {
        libr9::finish_replace(path).unwrap_or_else(|err| libr9::fail(path, err));
    }
    let old = command.output.and_then(|path| path_stat(path).ok());
    let mut is_replaced = false;
    let mut text = Text::new();
    let mut take = |name, file: Result<File, Error>| {
        let is_old = file.and_then(|file| read(file, &mut text, old.as_ref()));
        is_replaced |= is_old.unwrap_or_else(|err| libr9::fail(name, err));
    };
    match first {
        None => take("stdin", Ok(File::stdin())),
        Some(first) => {
            for path in core::iter::once(first).chain(files) {
                take(path, File::open(path, libr9::OREAD));
            }
        }
    }
    text.split().unwrap_or_else(|err| libr9::fail("lines", err));

    if command.is_check {
        if let Some(line) = text.disorder(&command.order, command.is_unique) {
            libr9::fail(&format!("{}:{line}", first.unwrap_or("stdin")), "out of order".into());
        }
        return;
    }
    text.sort(&command.order, command.is_unique);
    let Some(path) = command.output else {
        write(&text, File::stdout());
        return;
    };
    match old {
        Some(old) if is_replaced => {
            replace(path, &old, &text).unwrap_or_else(|err| libr9::fail(path, err));
        }
        _ => {
            let file = File::create(path, OWRITE, PERMS);
            write(&text, file.unwrap_or_else(|err| libr9::fail(path, err)));
        }
    }
}

fn usage() -> ! {
    libr9::usage(
        "sort [-cmuMbdfginrw] [-t x] [-k pos1[,pos2]] [+pos1 [-pos2]] [-o output] [file ...]",
    )
}

/// Add what `file` holds to `text`, and return whether it is the file `old`.  One that says it is
/// empty, as devices do, never is: there is nothing in it to lose.
fn read(file: File, text: &mut Text, old: Option<&OwnedStat>) -> Result<bool, Error> {
    let stat = file.stat()?;
    text.reserve(usize::try_from(stat.length).unwrap_or(usize::MAX))?;
    let mut input = Input::new(file);
    while let Some(block) = input.block()? {
        text.add(block)?;
    }
    text.end_file()?;
    Ok(stat.length > 0 && old.is_some_and(|old| old.is_same_file(&stat)))
}

/// Write `text` to `file`.  A write that fails ends the program.
fn write(text: &Text, file: File) {
    let mut out = Output::new(file);
    let _ = text.write(|block| {
        out.write(block);
        Ok(())
    });
}

/// Put a file with `text` in it in the place of the one at `path`, whose stat is `old`.
fn replace(path: &str, old: &OwnedStat, text: &Text) -> Result<(), Error> {
    File::open(path, OWRITE)?.close()?;
    let new = format!("{path}.~sort");
    let written = File::create(&new, OWRITE, PERMS).and_then(|file| {
        text.write(|block| file.write(block))?;
        if file.stat()?.mode != old.mode {
            file.wstat(&Stat { mode: old.mode, ..Stat::unchanged() })?;
        }
        file.close()
    });
    written.and_then(|()| libr9::path_replace(path, &new)).inspect_err(|_| {
        let _ = libr9::path_remove(&new);
    })
}
