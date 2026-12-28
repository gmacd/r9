//! Plan 9's `bind`: `bind [-abc] new old` binds the file `new` onto the file
//! `old` in the name space the command shares with the process that ran it.
//! `-b` puts `new` before what is there and `-a` after it, and without either
//! `new` replaces it.  `-c` lets files be created in `new`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut how = libr9::MREPL;
    while let Some(flag) = flags.next_flag() {
        how |= match flag {
            'a' => libr9::MAFTER,
            'b' => libr9::MBEFORE,
            'c' => libr9::MCREATE,
            _ => usage(),
        };
    }
    let mut names = flags.operands();
    let (Some(new), Some(old), None) = (names.next(), names.next(), names.next()) else { usage() };
    if how & libr9::MAFTER != 0 && how & libr9::MBEFORE != 0 {
        usage()
    }
    if let Err(err) = libr9::path_bind(new, old, how) {
        libr9::fail(&format!("{new} {old}"), err)
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("bind [-abc] new old")
}
