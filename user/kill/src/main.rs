//! Plan 9's `kill`: `kill name ...` prints, for each live process whose name
//! is one of the names, the line `@ echo kill >/proc/<pid>/ctl`, in ascending
//! pid order, and never its own process.  The `@` has a subshell do it, so that `rc`, which
//! ends at a redirection that fails, goes on to the next line when a process has ended by itself.  `kill -x pid ...`,
//! r9's own flag until there is a shell to run the printed lines, writes
//! `kill` to each `/proc/<pid>/ctl` itself, and `kill -n note pid ...`, r9's own too,
//! writes `note` to each `/proc/<pid>/note`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::vec::Vec;

use libr9::{Error, File, Output};

/// The program's main: the runtime's `_start` calls it.  An operand of `-x` or `-n`
/// that is no pid is a usage error, found before any process is killed.  The exit
/// status is the last error reported, such as of a pid that is not there.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut message = None;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'x' => message = Some(("ctl", "kill")),
            'n' => message = Some(("note", flags.value().unwrap_or_else(|| usage()))),
            _ => usage(),
        }
    }
    let names: Vec<&str> = flags.operands().collect();
    if names.is_empty() {
        usage()
    }
    let Some((file, text)) = message else {
        return print_lines(&names).unwrap_or_else(|err| libr9::fail("/proc", err));
    };
    let Ok(pids) = names.iter().map(|name| name.parse()).collect::<Result<Vec<u64>, _>>() else {
        usage()
    };
    for pid in pids {
        if let Err(err) = send(pid, file, text) {
            libr9::report(&format!("{pid}"), err);
        }
    }
}

/// Write `text` to the `file` of the process `pid`.
fn send(pid: u64, file: &str, text: &str) -> Result<(), Error> {
    File::open(&format!("/proc/{pid}/{file}"), libr9::OWRITE)?.write(text.as_bytes())
}

/// Print the `echo` line of every live process whose name is one of `names`,
/// but not this process's own.
fn print_lines(names: &[&str]) -> Result<(), Error> {
    let own = libr9::file_number("#c/pid")?;
    let mut out = Output::stdout();
    for process in libr9::processes()? {
        if process.pid != own && names.contains(&&*process.name) {
            writeln!(out, "@ echo kill >/proc/{}/ctl", process.pid);
        }
    }
    Ok(())
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("kill name ... | kill -x pid ... | kill -n note pid ...")
}
