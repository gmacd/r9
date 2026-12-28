//! Plan 9's `cp`: `cp [-x] file1 file2` copies the plain file `file1` to `file2`,
//! and `cp [-x] file ... directory` copies each file into the directory under its
//! own name.  A directory among the sources and a copy onto the file it came from
//! are errors.  A new `file2` takes `file1`'s mode and an existing one keeps its
//! own, and `-x` sets `file1`'s mode over it; there is no clock yet, so every
//! file's time is zero and `-x` has no time to set.  A file that cannot be copied
//! is reported and the next gets its turn.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;
use libr9::{Error, File, Stat, path, path_stat};

/// The bytes a copy reads and writes at once.
const BLOCK: usize = 8192;

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut preserve = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'x' => preserve = true,
            _ => usage(),
        }
    }
    let names: Vec<&str> = flags.operands().collect();
    if names.len() < 2 {
        usage()
    }
    let last = names[names.len() - 1];
    if path_stat(last).is_ok_and(|stat| stat.is_dir()) {
        for source in &names[..names.len() - 1] {
            let mut buf = [0; path::PATH_MAX];
            match path::join(last, path::base_name(source), &mut buf) {
                Ok(dest) => {
                    copy(source, dest, preserve).unwrap_or_else(|err| libr9::report(source, err))
                }
                Err(err) => libr9::report(source, err),
            }
        }
    } else if names.len() == 2 {
        copy(names[0], names[1], preserve).unwrap_or_else(|err| libr9::report(names[0], err));
    } else {
        usage()
    }
}

fn usage() -> ! {
    libr9::usage("cp [-x] file1 file2 | cp [-x] file ... directory")
}

/// Copy the plain file `source` to `dest`, by blocks through [`File::write`], so a
/// write that fails is this file's error and the command goes on.  A directory is
/// refused, and so is a `dest` that is the file `source` already is, which a create
/// would empty.  A new `dest` takes `source`'s mode; with `preserve` an existing one
/// takes it too.
fn copy(source: &str, dest: &str, preserve: bool) -> Result<(), Error> {
    let source_stat = path_stat(source)?;
    if source_stat.is_dir() {
        return Err("is a directory".into());
    }
    if path_stat(dest).is_ok_and(|dest| dest.is_same_file(&source_stat)) {
        return Err("cannot copy a file onto itself".into());
    }
    let input = File::open(source, libr9::OREAD)?;
    let file = File::create(dest, libr9::OWRITE, source_stat.mode)?;
    let mut block = [0; BLOCK];
    loop {
        let got = input.read(&mut block)?;
        if got == 0 {
            break;
        }
        file.write(&block[..got])?;
    }
    if preserve {
        file.wstat(&Stat { mode: source_stat.mode, ..Stat::unchanged() })?;
    }
    Ok(())
}
