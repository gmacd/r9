//! Plan 9's `ps`: one line per process, as `ps(1)` prints a subset of: whom it belongs to,
//! left-aligned in 10 columns, a space, the pid right-aligned in 8 columns, the user
//! and the system time, in minutes and seconds, in 8 columns each, a space, the state left-aligned
//! in 10 columns, a space, and the name.  With `-r` the time since the start of the process comes before the user time.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::Output;

const USAGE: &str = "ps [-r]";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut has_real = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'r' => has_real = true,
            _ => libr9::usage(USAGE),
        }
    }
    if flags.operands().next().is_some() {
        libr9::usage(USAGE)
    }
    let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
    let mut out = Output::stdout();
    for process in processes {
        write!(out, "{:<10} {:>8}", process.owner, process.pid);
        for ms in has_real.then_some(process.real).into_iter().chain([process.user, process.system])
        {
            let seconds = ms / 1000;
            write!(out, "{:>5}:{:02}", seconds / 60, seconds % 60);
        }
        writeln!(out, " {:<10} {}", process.state, process.name);
    }
}
