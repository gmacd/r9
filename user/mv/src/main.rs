//! Plan 9's `mv`: `mv file ... target` moves each file to `target`.  When
//! `target` is a directory each file goes into it under its own name; otherwise
//! there must be one file and one target.  A move within one directory is a rename,
//! and a plain file across directories is copied by blocks and then the source is
//! removed; a directory across directories is refused.  A file that cannot be moved
//! is reported and the next gets its turn.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;
use libr9::{Error, File, path, path_remove, path_stat, path_wstat};

/// The bytes a copy reads and writes at once.
const BLOCK: usize = 8192;

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let names: Vec<&str> = flags.operands().collect();
    if names.len() < 2 {
        usage()
    }
    let target = names[names.len() - 1];
    if path_stat(target).is_ok_and(|stat| stat.is_dir()) {
        for source in &names[..names.len() - 1] {
            let mut buf = [0; path::PATH_MAX];
            match path::join(target, path::base_name(source), &mut buf) {
                Ok(dest) => move_one(source, dest).unwrap_or_else(|err| libr9::report(source, err)),
                Err(err) => libr9::report(source, err),
            }
        }
    } else if names.len() == 2 {
        move_one(names[0], names[1]).unwrap_or_else(|err| libr9::report(names[0], err));
    } else {
        usage()
    }
}

fn usage() -> ! {
    libr9::usage("mv file ... target")
}

/// Move the file or directory `source` to `dest`.  Within one directory this is one
/// rename, and a `dest` that is there is removed first, for a server refuses a
/// rename onto an existing name.  Across directories a plain file is copied by
/// blocks into a new file with `source`'s mode, and `source` is removed only when
/// the whole copy succeeded; a failed copy leaves `source` and removes the part
/// written to `dest`.  Moving a directory to another directory is refused, and so
/// is a move onto the file the source already is, which is told before anything
/// changes.
fn move_one(source: &str, dest: &str) -> Result<(), Error> {
    let source_stat = path_stat(source)?;
    let dest_stat = path_stat(dest).ok();
    if dest_stat.as_ref().is_some_and(|dest| dest.is_same_file(&source_stat)) {
        return Err("cannot move a file onto itself".into());
    }
    let mut from = [0; path::PATH_MAX];
    let mut to = [0; path::PATH_MAX];
    if parent(source, &mut from)? == parent(dest, &mut to)? {
        if dest_stat.is_some() {
            path_remove(dest)?;
        }
        return rename(source, dest);
    }
    if source_stat.is_dir() {
        return Err("cannot move a directory to another directory".into());
    }
    let file = File::create(dest, libr9::OWRITE, source_stat.mode)?;
    if let Err(err) = copy_into(source, &file) {
        path_remove(dest).ok();
        return Err(err);
    }
    path_remove(source)
}

/// Rename `source` to the name of `dest` with one wstat that changes only the name.
fn rename(source: &str, dest: &str) -> Result<(), Error> {
    let change = libr9::Stat { name: path::base_name(dest), ..libr9::Stat::unchanged() };
    path_wstat(source, &change)
}

/// The directory `path` is in, cleaned: all but its last element, `/` for a path
/// under the root, and `.` for one with no element.
fn parent<'a>(path: &'a str, buf: &'a mut [u8]) -> Result<&'a str, Error> {
    let trimmed = path.trim_end_matches('/');
    match trimmed.rfind('/') {
        Some(slash) if slash > 0 => path::clean(&trimmed[..slash], buf),
        Some(_) => path::clean("/", buf),
        None => path::clean(".", buf),
    }
}

/// Copy the plain file `source` into the open file `dest`, by blocks through
/// [`File::write`], so a read or a write that fails is this file's error.
fn copy_into(source: &str, dest: &File) -> Result<(), Error> {
    let input = File::open(source, libr9::OREAD)?;
    let mut block = [0; BLOCK];
    loop {
        let got = input.read(&mut block)?;
        if got == 0 {
            break;
        }
        dest.write(&block[..got])?;
    }
    Ok(())
}
