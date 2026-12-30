//! Plan 9's `cp`: `cp [-x] file ... target` copies each plain file into the
//! directory `target` under its own name, or one file to `target` when that is no
//! directory.  A new file takes the mode of the one it is copied from and an
//! existing one keeps its own, unless `-x` sets it.  `-x` does not set the
//! modification time until there is a clock.  A file that cannot be copied is
//! reported and the next gets its turn; what was written of a new file by then stays.
//!
//! A file that is there is replaced only once the copy is whole, so it is the old one or the new
//! one also when the power goes, and there must be room for both.  What can't be replaced, such as
//! a device, is written in place.  The name `name.~old` is for this: a file
//! called so counts as what a loss of power left of `name`, and goes when `name` is replaced.
//!
//! `cannot copy a file onto itself` can also mean two files on two mounts that have the same
//! number and name, when they are alike in all else, with what is in them, or while the first is
//! being written: they may be one, which would be lost.  When they are two, removing the target
//! gets round it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::Copying;

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let _ = libr9::on_note(libr9::remove_unfinished);
    let mut flags = libr9::flags();
    let mut preserve = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'x' => preserve = true,
            _ => usage(),
        }
    }
    if !libr9::each_target(flags.operands(), |file, dest| {
        Copying::start(file, dest)?.finish(preserve)
    }) {
        usage()
    }
}

fn usage() -> ! {
    libr9::usage("cp [-x] file ... target")
}
