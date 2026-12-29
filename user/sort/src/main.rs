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
//! there is no memory for, ends the program.  An `output` that is not read is emptied and
//! written.
//!
//! # An output that is also read
//!
//! The new text is written beside it, as `output.~sort`, and takes its place when it is whole,
//! with its permissions.  When that fails the old one is as it was.
//!
//! - A server that is mounted twice doesn't say that its files are the same ones, so a file that
//!   only may be read is replaced in this way too.  A replacement that is refused because of a
//!   bind ends the program, unless the file is none that is read.
//! - An `interrupt` removes `output.~sort` and ends the program, or, once the new one is whole,
//!   waits until it is in place.
//! - The old one is called `output.~old` for a moment, while the new one is still
//!   `output.~sort` and nothing is called `output`.  A machine that stops there leaves both
//!   whole.  The next `sort -o output` gives the old one its name back.
//! - A `output.~sort` that is there already, from a `sort` that was cut short or somebody
//!   else's, is left alone.  `sort` ends and says to remove it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{boxed::Box, format, string::String};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use libr9::{
    ERR_BOUND, ERR_ELSEWHERE, Error, File, Input, OWRITE, Output, OwnedStat, Stat, path_stat,
};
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
    if let Some(old) = old.filter(|old| old.may_be_read) {
        match replace(path, &old.stat, &text) {
            Ok(()) => return,
            Err((_, err)) if !old.is_read && (err == ERR_BOUND || err == ERR_ELSEWHERE) => {}
            Err((path, err)) => libr9::fail(&path, err),
        }
    }
    let file = File::create(path, OWRITE, PERMS);
    write(&text, file.unwrap_or_else(|err| libr9::fail(path, err)));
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
    /// One of the input has its number, on whatever mount.
    may_be_read: bool,
}

impl Old {
    fn new(stat: OwnedStat) -> Old {
        Old { stat, is_read: false, may_be_read: false }
    }

    /// Take note of `input`, a file that is read.  One that says it is empty, as devices do,
    /// doesn't matter: there is nothing in it to lose.
    fn compare(&mut self, input: &OwnedStat) {
        let number = |stat: &OwnedStat| (stat.ty, stat.qid.path, stat.qid.ty);
        if input.length > 0 {
            self.is_read |= self.stat.may_be_same_file(input);
            self.may_be_read |= number(&self.stat) == number(input);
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

/// The file that [`replace`] makes, from before it is there until it is in its place, or null.
static NEW: AtomicPtr<String> = AtomicPtr::new(ptr::null_mut());

/// Whether files are being renamed.
static IS_RENAMING: AtomicBool = AtomicBool::new(false);

/// Handle a note: one that ends the program takes the new file with it, and an `interrupt` that
/// comes between two renames doesn't end it.
fn clean_up(note: &str) -> bool {
    if IS_RENAMING.load(Ordering::Relaxed) {
        return note == "interrupt";
    }
    // SAFETY: the pointer is null or that of a `String` that is never freed or changed.
    if let Some(new) = unsafe { NEW.load(Ordering::Relaxed).as_ref() } {
        let _ = libr9::remove(new);
    }
    false
}

/// Put a file with `text` in it in the place of the one at `path`, whose stat is `old`.  A
/// failure is told with the path of the file at fault.
fn replace(path: &str, old: &OwnedStat, text: &Text) -> Result<(), (String, Error)> {
    let fault = |err| (path.into(), err);
    File::open(path, OWRITE).and_then(File::close).map_err(fault)?;
    let new: &'static mut String = Box::leak(Box::new(format!("{path}.~sort")));
    let at = ptr::from_mut(new);
    // SAFETY: the `String` is never freed, and from here on it is only read.
    let new = unsafe { &*at };
    let new_fault = |err| (new.clone(), err);
    match path_stat(new) {
        Err(err) if err.is_not_found() => {}
        Err(err) => return Err(new_fault(err)),
        Ok(_) => return Err(new_fault("file already exists: remove it first".into())),
    }
    let _ = libr9::on_note(clean_up);
    NEW.store(at, Ordering::Relaxed);
    let file = File::create(new, OWRITE, old.mode & 0o777).map_err(|err| {
        NEW.store(ptr::null_mut(), Ordering::Relaxed);
        new_fault(err)
    })?;
    let written = text.write(|block| file.write(block)).and_then(|()| {
        if file.stat()?.mode != old.mode {
            file.wstat(&Stat { mode: old.mode, ..Stat::unchanged() })?;
        }
        file.close()
    });
    IS_RENAMING.store(true, Ordering::Relaxed);
    let replaced = written.map_err(new_fault).and_then(|()| {
        let replaced = libr9::path_replace(path, new);
        let _ = libr9::finish_replace(path);
        replaced.map_err(fault)
    });
    if replaced.is_err() {
        let _ = libr9::path_remove(new);
    }
    NEW.store(ptr::null_mut(), Ordering::Relaxed);
    IS_RENAMING.store(false, Ordering::Relaxed);
    replaced
}
