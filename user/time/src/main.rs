//! Plan 9's `time`: `time command [arg ...]` runs a command, and then prints on descriptor 2 how
//! long that took, as in `0.052r`, a tab and `ed -`: the seconds from before the program was looked for until
//! it had ended.  The seconds that it computed are left out, as the kernel doesn't count them.
//!
//! A command without a `/` is one of `/bin`.  The exit status is the command's.  An `interrupt`
//! goes to the command too, and `time` waits for its end.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, vec::Vec};

use libr9::{Ended, Error, Forked};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let words: Vec<&str> = libr9::args().skip(1).collect();
    let Some((command, args)) = words.split_first() else { libr9::usage("time command [arg ...]") };
    let _ = libr9::on_note(|note| note == "interrupt");
    let start = libr9::nsec();
    let ended = run(command, args).unwrap_or_else(|err| libr9::fail(command, err));
    let milliseconds = (libr9::nsec() - start) / 1_000_000;
    let (seconds, rest) = (milliseconds / 1000, milliseconds % 1000);
    libr9::eprintln!("{seconds}.{rest:03}r \t{}", words.join(" "));
    libr9::exits(&ended.status)
}

/// Run `command` in a child, and wait until it has ended.
fn run(command: &str, args: &[&str]) -> Result<Ended, Error> {
    let child = match libr9::fork(libr9::RFPROC | libr9::RFFDG)? {
        Forked::Child => {
            if command.contains('/') {
                libr9::exec(command, args);
            } else {
                libr9::exec(&format!("/bin/{command}"), args);
            }
            libr9::fail(command, libr9::last_error())
        }
        Forked::Parent(child) => child,
    };
    loop {
        match libr9::wait() {
            Ok(ended) if ended.pid == child => return Ok(ended),
            Err(err) if !err.is_interrupted() => return Err(err),
            _ => {}
        }
    }
}
