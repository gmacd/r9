//! Plan 9's `du`: `du [-aefhnqstu] [-b size] [-p prefix] [file ...]` prints how many Kbytes are in each directory in the files, and in
//! each file named, or in the current directory.  Sizes are rounded up to whole Kbytes, or to `-b`.
//!
//! - `-a` has a line for each file too, and `-s` only for those named.
//! - `-n` prints the exact bytes of each file, `-t` when it was changed, `-u` when it was read and `-q` the number
//!   of its qid.
//! - `-e` prints fractions, `-h` numbers below 1024 with a prefix, and `-p` units of a prefix.
//! - `-f` doesn't say what can't be read.
//!
//! A directory that is found twice below one of the files, as by a bind, counts once.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::format;

use libr9::{Dir, Error, Output, OwnedStat, path_stat};
use tools::usage::Options;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let Some((options, mut files)) = Options::parse(libr9::args().skip(1)) else {
        libr9::usage("du [-aefhnqstu] [-b size] [-p prefix] [file ...]")
    };
    if options.is_quiet {
        libr9::quiet();
    }
    if files.is_empty() {
        files.push(".");
    }
    let mut count = Count { options, seen: BTreeSet::new(), out: Output::stdout() };
    for name in files {
        count.seen.clear();
        match path_stat(name) {
            Ok(stat) => {
                let size = count.size(name, &stat);
                count.print(&stat, size, name);
            }
            Err(err) => libr9::report(name, err),
        }
    }
}

/// The work, and the directories it has been to below the file that is counted now.
struct Count {
    options: Options,
    seen: BTreeSet<(u16, u32, u64)>,
    out: Output,
}

impl Count {
    fn print(&mut self, stat: &OwnedStat, size: u64, name: &str) {
        writeln!(self.out, "{}", self.options.line(stat, size, name));
    }

    /// What is in the file or directory `name`.  Something that can't be read is reported.
    fn size(&mut self, name: &str, stat: &OwnedStat) -> u64 {
        if !stat.is_dir() {
            return self.options.size(stat);
        }
        self.seen.insert(id(stat));
        let mut total = 0;
        if let Err(err) = self.directory(name, &mut total) {
            libr9::report(name, err);
        }
        total
    }

    /// Add to `total` what is in the directory `name`, and print the lines for it.
    fn directory(&mut self, name: &str, total: &mut u64) -> Result<(), Error> {
        let entries = Dir::open(name)?.read_all()?;
        for stat in entries {
            if stat.is_dir() && self.seen.contains(&id(&stat)) {
                continue;
            }
            let path = format!("{}/{}", name.trim_end_matches('/'), stat.name);
            let size = self.size(&path, &stat);
            *total = total.saturating_add(size);
            if !self.options.is_summary && (stat.is_dir() || self.options.is_all) {
                self.print(&stat, size, &path);
            }
        }
        Ok(())
    }
}

/// What tells a directory from others.
fn id(stat: &OwnedStat) -> (u16, u32, u64) {
    (stat.ty, stat.dev, stat.qid.path)
}
