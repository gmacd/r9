//! Plan 9's `mkdir`: `mkdir [-p] [-m mode] dirname ...` makes each directory named,
//! with the permissions `mode`, in octal, or 0777.  With `-p` it makes the missing
//! parents too, with the same permissions, and a directory that is there already is
//! no error.  A directory that cannot be made is reported and the next gets its
//! turn.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, File, path, path_stat};

/// The permissions a directory can have, and has without `-m`.
const PERMS: u32 = 0o777;

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut parents = false;
    let mut perm = PERMS;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'p' => parents = true,
            'm' => perm = flags.value().and_then(octal).unwrap_or_else(|| usage()),
            _ => usage(),
        }
    }
    let mut names = flags.operands().peekable();
    if names.peek().is_none() {
        usage()
    }
    for name in names {
        make(name, perm, parents).unwrap_or_else(|err| libr9::report(name, err));
    }
}

fn usage() -> ! {
    libr9::usage("mkdir [-p] [-m mode] dirname ...")
}

/// The permissions `text` gives, or `None` when it is not octal digits or has other
/// bits.
fn octal(text: &str) -> Option<u32> {
    let is_digits = text.bytes().all(|byte| byte.is_ascii_digit());
    let perm = u32::from_str_radix(text, 8).ok()?;
    (is_digits && perm <= PERMS).then_some(perm)
}

/// Make the directory `name`, and with `parents` those it is in.  It is looked for
/// first because a create empties a file that is there.
fn make(name: &str, perm: u32, parents: bool) -> Result<(), Error> {
    match path_stat(name) {
        Ok(stat) if parents && stat.is_dir() => return Ok(()),
        Ok(_) => return Err("file already exists".into()),
        Err(err) if !err.is_not_found() => return Err(err),
        Err(_) => {}
    }
    if parents {
        make_parents(name, perm)?;
    }
    create(name, perm)
}

/// Make the directories missing on the way to `name`.  The path is cleaned as the
/// kernel does it, so no slash is left at its end to make `name` a parent.
fn make_parents(name: &str, perm: u32) -> Result<(), Error> {
    let mut buf = [0; path::PATH_MAX];
    let name = path::clean(name, &mut buf)?;
    for (at, _) in name.match_indices('/').filter(|&(at, _)| at > 0) {
        let parent = &name[..at];
        match path_stat(parent) {
            Err(err) if err.is_not_found() => create(parent, perm)?,
            found => drop(found?),
        }
    }
    Ok(())
}

/// Make the one directory `name`, which is not there.
fn create(name: &str, perm: u32) -> Result<(), Error> {
    File::create(name, libr9::OREAD, libr9::DMDIR | perm).map(drop)
}
