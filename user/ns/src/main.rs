//! Plan 9's `ns`: `ns [pid]` prints the name space of the process `pid`, or its own, as the
//! commands for `rc` that make it again.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

use libr9::{Error, Input, Output};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let mut operands = flags.operands();
    let pid = match (operands.next(), operands.next()) {
        (None, _) => libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err)),
        (Some(pid), None) => pid.parse().unwrap_or_else(|_| usage()),
        _ => usage(),
    };
    let path = format!("/proc/{pid}/ns");
    print(&path).unwrap_or_else(|err| libr9::fail(&path, err));
}

/// Print the file `path`.
fn print(path: &str) -> Result<(), Error> {
    let mut input = Input::open(path)?;
    let mut out = Output::stdout();
    while let Some(block) = input.block()? {
        out.write(block);
    }
    Ok(())
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("ns [pid]")
}
