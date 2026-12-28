//! Plan 9's `rm`: `rm [-fr] file ...` removes each file or directory named.  A
//! directory is removed only when empty; with `-r` a directory's whole contents
//! are removed first, and `-r` on a plain file removes the file.  `-f` reports
//! nothing for a file that is not there.  A file that cannot be removed is
//! reported and the next gets its turn.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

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
        remove(name, recursive).unwrap_or_else(|err| {
            if !force || !err.is_not_found() {
                libr9::report(name, err)
            }
        });
    }
}

fn usage() -> ! {
    libr9::usage("rm [-fr] file ...")
}

/// Remove the file or directory `name`, with the whole contents of a directory
/// first when `recursive`: its entries are all collected before any is removed,
/// so the directory may change while the tree goes.
fn remove(name: &str, recursive: bool) -> Result<(), Error> {
    if recursive {
        match Dir::open(name) {
            Ok(mut dir) => {
                let mut buf = [0; path::PATH_MAX];
                for entry in dir.read_all()? {
                    let child = path::join(name, &entry.name, &mut buf)?;
                    remove(child, true)?;
                }
            }
            Err(err) if !err.is_not_directory() => return Err(err),
            Err(_) => {}
        }
    }
    path_remove(name)
}
