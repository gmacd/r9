//! Plan 9's `mv`: `mv file ... target` moves each file into the directory `target`
//! under its own name, or one file to `target` when that is no directory.  A move
//! within one directory is a rename.  A plain file goes to another directory as
//! `cp -x` copies it, and is then removed; a directory does not.  A file that is
//! there already is replaced once the other is whole, so that also a loss of power leaves one of
//! them, though `diskfs -r` may have to give the old one its name back.  The name
//! `name.~old` is for this: a file called so counts as what a loss of power left of `name`, and goes
//! when `name` is replaced.  A file that cannot be
//! moved is reported and the next gets its turn.
//!
//! `cannot move a file onto itself` can also mean two files on two mounts that have the same
//! number and name, when they are alike in all else, with what is in them, or while the first is
//! being written: they may be one, which would be lost.  When they are two, removing the target
//! gets round it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

use libr9::{
    Copying, ERR_BOUND, ERR_ELSEWHERE, Error, Fault, File, Stat, path, path_remove, path_stat,
    path_wstat,
};

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let _ = libr9::on_note(libr9::remove_unfinished);
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || !libr9::each_target(flags.operands(), move_file) {
        libr9::usage("mv file ... target")
    }
}

/// Move the file or directory `source` to `dest`, once it is known that both are
/// not one file and that `dest` is no directory.
fn move_file<'a>(source: &'a str, dest: &'a str) -> Result<(), Fault<'a>> {
    let stat = path_stat(source).map_err(|err| (source, err))?;
    let old = path_stat(dest).ok();
    if old.as_ref().is_some_and(|old| libr9::may_be_one(source, &stat, dest, old)) {
        return Err((source, "cannot move a file onto itself".into()));
    }
    let (mut from, mut to) = ([0; path::PATH_MAX], [0; path::PATH_MAX]);
    let (from, old_name) = split(source, &mut from).map_err(|err| (source, err))?;
    let (to, name) = split(dest, &mut to).map_err(|err| (dest, err))?;
    if from != to && stat.is_dir() {
        return Err((source, "cannot move a directory to another directory".into()));
    }
    if old.as_ref().is_some_and(|old| old.is_dir()) {
        return Err((dest, "is a directory".into()));
    }
    if from != to {
        copy(source, dest)
    } else if old.is_some() {
        replace(source, &format!("{from}/{old_name}"), dest, &format!("{to}/{name}"))
    } else {
        path_wstat(source, &Stat { name, ..Stat::unchanged() }).map_err(|err| (source, err))
    }
}

/// Have `new`, the whole path of `source`, take the place of the file at `path`, that of `dest` in the
/// same directory.  It is copied there if it can't: a path in one directory can lead to another
/// one that is bound there.
fn replace<'a>(source: &'a str, new: &str, dest: &'a str, path: &str) -> Result<(), Fault<'a>> {
    match libr9::replace_file(path, new) {
        Err(err) if err == ERR_ELSEWHERE => copy(source, dest),
        Err(err) if err == ERR_BOUND => Err((dest, err)),
        Err(err) => {
            if path_stat(path).is_err_and(|err| err.is_not_found()) {
                libr9::report(dest, "is called .~old at its end now".into());
            }
            Err((source, err))
        }
        Ok(()) => Ok(()),
    }
}

/// Copy `source` to `dest` and remove it.  When the copy fails, what there is of a new `dest` is
/// removed instead, and an old one is as it was unless it can only be written in place.
fn copy<'a>(source: &'a str, dest: &'a str) -> Result<(), Fault<'a>> {
    let copying = Copying::start(source, dest)?;
    let is_made = copying.is_made();
    copying.finish(true).inspect_err(|_| {
        if is_made {
            path_remove(dest).unwrap_or_else(|err| libr9::report(dest, err));
        }
    })?;
    path_remove(source).map_err(|err| (source, err))
}

/// The directory `path` is in, from the root, and its name there.  The path is
/// cleaned as the kernel does it, so two paths of one directory are the same text.
fn split<'a>(path: &str, buf: &'a mut [u8]) -> Result<(&'a str, &'a str), Error> {
    let (mut cwd, mut whole) = ([0; path::PATH_MAX], [0; 2 * path::PATH_MAX]);
    let whole = if path.starts_with(['/', '#']) {
        path
    } else {
        let dir = File::open(".", libr9::OREAD)?;
        let len = libr9::fd2path(dir.fd(), &mut cwd).ok_or_else(libr9::last_error)?;
        let dir = core::str::from_utf8(&cwd[..len]).map_err(|_| "bad path")?;
        path::join(dir, path, &mut whole)?
    };
    let clean = path::clean(whole, buf)?;
    Ok(clean.rsplit_once('/').unwrap_or((clean, "")))
}
