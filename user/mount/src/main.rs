//! Plan 9's `mount`: `mount [-a|-b] [-c] servefile old [spec]` mounts the tree
//! a 9P2000 file server serves through `servefile` onto `old` in the name space
//! the command shares with the process that ran it.  `-b` puts the tree before
//! what is there and `-a` after it, and without either the tree replaces it.
//! `-c` lets files be created in it.  `spec` is the name of the tree to ask the
//! server for.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

use libr9::File;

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
    let (Some(servefile), Some(old), spec, None) =
        (names.next(), names.next(), names.next(), names.next())
    else {
        usage()
    };
    if how & libr9::MAFTER != 0 && how & libr9::MBEFORE != 0 {
        usage()
    }
    let server = File::open(servefile, libr9::ORDWR);
    if let Err(err) = server.and_then(|server| libr9::path_mount(&server, old, how, spec)) {
        libr9::fail(&format!("{servefile} {old}"), err)
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("mount [-a|-b] [-c] servefile old [spec]")
}
