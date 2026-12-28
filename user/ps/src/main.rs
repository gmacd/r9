//! Plan 9's `ps`: one line per process, as `ps(1)` prints a subset of: the
//! pid right-aligned in 8 columns, a space, the state left-aligned in 10
//! columns, a space, and the name.  It takes no arguments.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::Output;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || flags.operands().next().is_some() {
        libr9::usage("ps")
    }
    let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
    let mut out = Output::stdout();
    for process in processes {
        writeln!(out, "{:>8} {:<10} {}", process.pid, process.state, process.name);
    }
}
