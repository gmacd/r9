//! Plan 9's `rm`: `rm [-fr] file ...` removes each file or directory named.  A
//! directory is removed only when empty; with `-r` a directory's whole contents
//! are removed first, and `-r` on a plain file removes the file.  `-f` reports
//! nothing for a file that is not there.  A file that cannot be removed is
//! reported and the next gets its turn, in a directory too, and then each directory
//! above it is reported as not empty.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use libr9::{Dir, Error, path, path_remove};

/// The program's main: the runtime's `_start` calls it.  The exit status is the
/// last error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut force = false;
    let mut recursive = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'f' => force = true,
            'r' => recursive = true,
            _ => usage(),
        }
    }
    let mut names = flags.operands().peekable();
    if names.peek().is_none() {
        usage()
    }
    for name in names {
        remove(name, force, recursive);
    }
}

fn usage() -> ! {
    libr9::usage("rm [-fr] file ...")
}

/// Remove the file or directory `name`, with the contents of a directory first when
/// `recursive`, and report what goes wrong.
fn remove(name: &str, force: bool, recursive: bool) {
    let emptied = if recursive { remove_contents(name, force) } else { Ok(()) };
    if let Err(err) = emptied.and_then(|()| path_remove(name))
        && !(force && err.is_not_found())
    {
        libr9::report(name, err)
    }
}

/// Remove all that is in `name`, which is nothing for a plain file.  The directory
/// is closed before its entries are removed, or a deep tree would take more
/// descriptors than there are.
fn remove_contents(name: &str, force: bool) -> Result<(), Error> {
    let entries = match Dir::open(name) {
        Ok(mut dir) => dir.read_all()?,
        Err(err) if err.is_not_directory() => return Ok(()),
        Err(err) => return Err(err),
    };
    for entry in entries {
        match path::join(name, &entry.name, &mut [0; path::PATH_MAX]) {
            Ok(path) => remove(path, force, true),
            Err(err) => libr9::report(&format!("{name}/{}", entry.name), err),
        }
    }
    Ok(())
}
