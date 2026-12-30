//! Plan 9's `time`: `time command [arg ...]` runs the command, and then prints on descriptor 2 how many seconds it
//! took, as in `1.50r`, with the start of the command line, and its status if that isn't empty.  This is also the status
//! of `time`.  The user and system times, which Plan 9 prints first, aren't known.
//!
//! A command whose name has no `/` is in `/bin`.  An interrupt ends it, and its time is printed then.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, vec::Vec};

use libr9::{Ended, Forked};

/// How many words of the command line are printed.
const WORDS: usize = 5;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let args: Vec<&str> = libr9::args().skip(1).collect();
    let Some((&command, rest)) = args.split_first() else { libr9::usage("time command [arg ...]") };
    let start = libr9::nsec();
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            if command.contains('/') {
                libr9::exec(command, rest);
            } else {
                libr9::exec(&format!("/bin/{command}"), rest);
            }
            libr9::fail(command, libr9::last_error())
        }
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => libr9::fail("fork", err),
    };
    let _ = libr9::on_note(|note| note == "interrupt");
    let ended = wait(pid);
    let hundredths = (libr9::nsec() - start) / 10_000_000;
    let mut line = format!("{}.{:02}r \t", hundredths / 100, hundredths % 100);
    for word in args.iter().take(WORDS) {
        line.extend([" ", word]);
    }
    if args.len() > WORDS {
        line.push_str(" ...");
    }
    if !ended.status.is_empty() {
        line.extend([" # status=", &ended.status]);
    }
    libr9::eprintln!("{line}");
    libr9::exits(&ended.status)
}

/// Wait for the command `pid`, also when a note comes or when a child ends that this process had before
/// it became `time`.
fn wait(pid: u64) -> Ended {
    loop {
        match libr9::wait() {
            Ok(ended) if ended.pid == pid => return ended,
            Ok(_) => {}
            Err(err) if err.is_interrupted() => {}
            Err(err) => libr9::fail("wait", err),
        }
    }
}
