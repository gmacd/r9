//! Plan 9's `sort`: `sort [-cmuMbdfginrw] [-t x] [-k pos1[,pos2]] [+pos1 [-pos2]] [-o output]
//! [-T dir] [file ...]` writes the lines of all the files, or of standard input when none is named, in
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
//! - `-T dir` is for temporary files, and there are none, so it does nothing.
//!
//! The flags and keys come before the files.  A file whose name starts with `+` and a digit
//! comes after `--`.  A last line without a newline gets one.
//!
//! Nothing is written before all is read and sorted.  An input that can't be read, or that
//! there is no memory for, ends the program.
//!
//! # An output that is there
//!
//! The new text is written beside it and takes its place when it is whole, with its permissions.
//! When that fails, or the power goes, the old one is as it was.
//!
//! - One that can't be replaced, such as a device or because of a bind, is emptied and written.  If
//!   it is also read, that ends the program instead.
//! - An `interrupt` removes the new file and ends the program, or, once that is whole, waits until
//!   it is in place.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

use libr9::{Error, File, Input, NewFile, Output, OwnedStat, path_stat};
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
    let output = command.output.filter(|_| !command.is_check);
    if let Some(path) = output {
        libr9::finish_replace(path).unwrap_or_else(|err| libr9::fail(path, err));
    }
    let mut old = output.and_then(|path| path_stat(path).ok()).map(Old::new);
    let mut text = Text::new();
    let mut take = |name, file: Result<File, Error>| {
        let read = file.and_then(|file| read(file, &mut text, old.as_mut()));
        read.unwrap_or_else(|err| libr9::fail(name, err));
    };
    match first {
        None => take("stdin", Ok(File::stdin())),
        Some(first) => {
            for path in core::iter::once(first).chain(files) {
                take(path, File::open(path, libr9::OREAD));
            }
        }
    }
    text.split(&command.order).unwrap_or_else(|err| libr9::fail("lines", err));

    if command.is_check {
        if let Some(line) = text.disorder(&command.order, command.is_unique) {
            libr9::fail(&format!("{}:{line}", first.unwrap_or("stdin")), "out of order".into());
        }
        return;
    }
    text.sort(&command.order, command.is_unique);
    let Some(path) = output else {
        write(&text, File::stdout());
        return;
    };
    let _ = libr9::on_note(libr9::remove_unfinished);
    let is_read = old.is_some_and(|old| old.is_read);
    let new = if is_read { NewFile::beside(path) } else { NewFile::create(path, PERMS) };
    new.and_then(|new| {
        text.write(|block| new.write(block))?;
        new.finish()
    })
    .unwrap_or_else(|err| libr9::fail(path, err));
}

fn usage() -> ! {
    libr9::usage(
        "sort [-cmuMbdfginrw] [-t x] [-k pos1[,pos2]] [+pos1 [-pos2]] \
         [-o output] [-T dir] [file ...]",
    )
}

/// The file that is to be written, as it was before.
struct Old {
    stat: OwnedStat,
    /// It is one of the input, as far as that can be told.
    is_read: bool,
}

impl Old {
    fn new(stat: OwnedStat) -> Old {
        Old { stat, is_read: false }
    }

    /// Take note of `input`, a file that is read.  One that says it is empty, as devices do,
    /// doesn't matter: there is nothing in it to lose.
    fn compare(&mut self, input: &OwnedStat) {
        if input.length > 0 {
            self.is_read |= self.stat.may_be_same_file(input);
        }
    }
}

/// Add what `file` holds to `text`.
fn read(file: File, text: &mut Text, old: Option<&mut Old>) -> Result<(), Error> {
    let stat = file.stat()?;
    if let Some(old) = old {
        old.compare(&stat);
    }
    text.reserve(usize::try_from(stat.length).unwrap_or(usize::MAX))?;
    let mut input = Input::new(file);
    while let Some(block) = input.block()? {
        text.add(block)?;
    }
    text.end_file()
}

/// Write `text` to `file`.  A write that fails ends the program.
fn write(text: &Text, file: File) {
    let mut out = Output::new(file);
    let _ = text.write(|block| {
        out.write(block);
        Ok(())
    });
}
