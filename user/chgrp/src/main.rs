//! Plan 9's `chgrp`: `chgrp [-uo] group file ...` changes the group of the files, or with `-u` or `-o` their
//! owner.  It goes on after a file that it can't change.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Stat, path_wstat};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut is_owner = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'u' | 'o' => is_owner = true,
            _ => usage(),
        }
    }
    let mut names = flags.operands().peekable();
    let name = names.next().filter(|name| !name.is_empty());
    let (Some(name), true) = (name, names.peek().is_some()) else { usage() };
    let keep = Stat::unchanged();
    let change = if is_owner { Stat { uid: name, ..keep } } else { Stat { gid: name, ..keep } };
    for file in names {
        if let Err(err) = path_wstat(file, &change) {
            libr9::report(file, err);
        }
    }
}

fn usage() -> ! {
    libr9::usage("chgrp [-uo] group file ...")
}
