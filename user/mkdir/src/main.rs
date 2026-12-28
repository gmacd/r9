//! Plan 9's `mkdir`: `mkdir [ -p ] [ -m mode ] dirname ...` makes each directory
//! named, with the permissions `-m` gives in octal, 0777 by default.  A file
//! or a directory that is there already is an error, unless `-p` and it is a
//! directory, which `-p` leaves alone; with `-p` the missing parents are made
//! with the same permissions, and a parent that is a file fails.  A directory
//! that cannot be made is reported as `mkdir: dirname: error` and the next
//! gets its turn, and the exit status is the last error reported.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, File};

/// The synopsis, printed when a flag or the operands are wrong.
const SYNOPSIS: &str = "mkdir [ -p ] [ -m mode ] dirname ...";

/// The permissions of a directory `-m` does not say: 0777.
const PERM: u32 = 0o777;

/// The error for a file or a directory that is there already, the text the
/// kernel and `ramfs` have for it.
const ERR_EXISTS: &str = "file already exists";

/// The error for a file used as a directory, the text the kernel has for it.
const ERR_NOTDIR: &str = "not a directory";

/// The program's main: the runtime's `_start` calls it.  The exit status is
/// the last error reported, of a directory that could not be made.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut parents = false;
    let mut perm = PERM;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'p' => parents = true,
            'm' => perm = octal(flags.value()),
            _ => libr9::usage(SYNOPSIS),
        }
    }
    let mut operands = flags.operands();
    match operands.next() {
        None => libr9::usage(SYNOPSIS),
        Some(name) => {
            make_one(name, perm, parents);
            for name in operands {
                make_one(name, perm, parents);
            }
        }
    }
}

/// The permissions `-m` gave, read as an octal number, or `usage` when it
/// gave none or what it gave is no octal number.
fn octal(value: Option<&str>) -> u32 {
    match value.and_then(|text| u32::from_str_radix(text, 8).ok()) {
        Some(perm) => perm,
        None => libr9::usage(SYNOPSIS),
    }
}

/// Make the directory `name`, reporting the error of one that cannot be made
/// and carrying on to the next.
fn make_one(name: &str, perm: u32, parents: bool) {
    if let Err(err) = make(name, perm, parents) {
        libr9::report(name, err);
    }
}

/// Make the directory `name` with the permissions `perm`.  With `parents`,
/// the missing parents are made with them too and a directory that is there
/// already is no error; otherwise a file or a directory that is there already
/// is [`ERR_EXISTS`], and what is not there is made as the kernel says.
fn make(name: &str, perm: u32, parents: bool) -> Result<(), Error> {
    match libr9::path_stat(name) {
        Ok(stat) => {
            return if stat.is_dir() && parents { Ok(()) } else { Err(ERR_EXISTS.into()) };
        }
        Err(err) if !err.is_not_found() => return Err(err),
        Err(_) => {}
    }
    if parents {
        make_parents(name, perm)?;
    }
    File::create(name, libr9::OREAD, libr9::DMDIR | perm).map(|_| ())
}

/// Make the parent directories of `name` that are not there, each with the
/// permissions `perm`, from the first missing one on.  A parent that is there
/// as a file fails with [`ERR_NOTDIR`], which is what the kernel says of a
/// file used as a directory.
fn make_parents(name: &str, perm: u32) -> Result<(), Error> {
    for (at, byte) in name.bytes().enumerate() {
        if byte != b'/' {
            continue;
        }
        let parent = &name[..at];
        if parent.is_empty() || parent.ends_with('/') {
            continue;
        }
        match libr9::path_stat(parent) {
            Ok(stat) if stat.is_dir() => {}
            Ok(_) => return Err(Error::from(ERR_NOTDIR)),
            Err(err) if err.is_not_found() => {
                File::create(parent, libr9::OREAD, libr9::DMDIR | perm).map(|_| ())?;
            }
            Err(err) => return Err(err),
        }
    }
    Ok(())
}
