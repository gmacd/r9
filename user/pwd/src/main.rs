//! Plan 9's `pwd`: prints the path of the current directory, as it was entered: through a
//! bind it is the path that was bound on.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || flags.operands().next().is_some() {
        libr9::usage("pwd")
    }
    let path = libr9::path_current().unwrap_or_else(|err| libr9::fail(".", err));
    libr9::println!("{path}");
}
