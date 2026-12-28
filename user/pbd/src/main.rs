//! Plan 9's `pbd`: prints the last element of the current directory's path, or `/` for the
//! root, without a newline, as a prompt wants it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::path;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || flags.operands().next().is_some() {
        libr9::usage("pbd")
    }
    let path = libr9::path_current().unwrap_or_else(|err| libr9::fail(".", err));
    libr9::print!("{}", path::base_name(&path));
}
