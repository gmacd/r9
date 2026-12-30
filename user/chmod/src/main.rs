//! Plan 9's `chmod`: `chmod mode file ...` changes the permissions of the files.  The mode is in octal, or as in
//! `go-w`: letters of `u`, `g`, `o` and `a` for whom, who are all when there are none; `+`, `-` or `=` to add, take away or
//! set; and letters of `r`, `w` and `x`, or `a` for append only, `l` for one user at a time
//! and `t` for temporary.  An octal mode leaves these last three as they are.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, Stat, path_stat, path_wstat};
use tools::chmod::Change;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut args = libr9::args().skip(1).peekable();
    let (Some(mode), true) = (args.next(), args.peek().is_some()) else { usage() };
    let change = Change::parse(mode).unwrap_or_else(|| usage());
    for name in args {
        if let Err(err) = change_mode(name, change) {
            libr9::report(name, err);
        }
    }
}

fn usage() -> ! {
    libr9::usage("chmod [0777 | [ugoa][+-=][rwxalt]] file ...")
}

fn change_mode(name: &str, change: Change) -> Result<(), Error> {
    let mode = change.apply(path_stat(name)?.mode);
    path_wstat(name, &Stat { mode, ..Stat::unchanged() })
}
