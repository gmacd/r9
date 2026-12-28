//! Plan 9's `unmount`: `unmount [new] old` removes `new` from what is mounted
//! on `old`, or everything mounted there when `new` is not given, in the name
//! space the command shares with the process that ran it.  One run removes one
//! member: a union that was bound to `old` takes a run for each.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let mut names = flags.operands();
    let result = match (names.next(), names.next(), names.next()) {
        (Some(old), None, None) => (old.into(), libr9::path_unmount(None, old)),
        (Some(new), Some(old), None) => {
            (format!("{new} {old}"), libr9::path_unmount(Some(new), old))
        }
        _ => usage(),
    };
    if let (what, Err(err)) = result {
        libr9::fail(&what, err)
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("unmount [new] old")
}
