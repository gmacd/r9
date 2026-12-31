//! The system call path: the numbers of the calls and the dispatch the
//! machine calls with the number and up to six arguments, returning the
//! value for the user's x0.
//!
//! The numbers come from `lib/syscalls.rs`, the one file both this
//! dispatch and the user runtime's stubs include, so the two sides cannot
//! drift apart.
//!
//! The convention on aarch64: the number comes in x8, the arguments in
//! x0-x5, the result in x0, and the call is an `svc #0`.  An unknown
//! number ends the process with `sys: bad syscall`.  A call that fails
//! returns -1 and sets the process's error string, which the `errstr`
//! call copies out.
//!
//! [`exits`] ends the process with the message it reads from user memory,
//! a pointer and a byte length, as the reason its parent collects, so it
//! never returns; the machine's trap path runs the dispatch with the
//! process's address space loaded, which is what the checked user memory
//! access reads through.  [`rfork`] and the `await` call return their
//! value like any other call.

include!("../../../lib/syscalls.rs");

/// The most bytes the `exits` message carries.
const EXITS_MSG_LEN: usize = 64;

/// The value a failed call returns: -1 in the caller's x0.
const ERR: u64 = u64::MAX;

/// A wait message has room for a [`DeathReason`](crate::proc::DeathReason) that is all quotes.
const _: () = assert!(AWAIT_LEN == 4 * 21 + 2 + 2 * crate::proc::DEATH_REASON_LEN);

/// The most bytes a read or a write moves through the kernel: the calls
/// read and write the device through a heap buffer of the request's length,
/// and a request longer than this is a short transfer of this many bytes.
pub const IOUNIT: usize = 8 * 1024;

mod exec;
mod file;
mod process;
mod text;

use crate::proc::Thread;
use exec::*;
use file::*;
use process::*;

pub(crate) use file::bounce_buffer;
pub(crate) use text::CallText;

/// Dispatch the system call `number` with `args`, the arguments in the user's x0-x5,
/// and `frame`, the machine's opaque handle to the trap frame of this call — the frame
/// a call that makes a child builds the child's saved state from, and that the end of a
/// note handler restores — and return the value for the user's x0.  An unknown number
/// ends the process with `sys: bad syscall`, and [`EXITS`] and [`EXITSALL`] end it with
/// their message, so those calls do not return; every other call returns its value, or
/// [`ERR`] with the process's error string set.
pub fn dispatch(number: u64, args: [u64; 6], frame: usize) -> u64 {
    match number {
        EXITS => exits(args[0], args[1], crate::proc::user_exited),
        EXITSALL => exits(args[0], args[1], crate::proc::user_died),
        RFORK => {
            let [entry, stack_len, arg] = [args[1], args[2], args[3]].map(|arg| arg as usize);
            rfork(args[0], Thread { entry, stack_len, arg }, frame)
        }
        AWAIT => r#await(args[0], args[1]),
        BRK => brk(args[0]),
        SLEEP => sleep(args[0]),
        NSEC => nsec(),
        OPEN => open(args[0], args[1], args[2]),
        CLOSE => close(args[0]),
        PREAD => pread(args[0], args[1], args[2], args[3]),
        PWRITE => pwrite(args[0], args[1], args[2], args[3]),
        SEEK => seek(args[0], args[1], args[2]),
        ERRSTR => errstr(args[0], args[1]),
        STATH => stath(args[0], args[1], args[2], args[3]),
        FSTAT => fstat(args[0], args[1], args[2]),
        CHDIR => chdir(args[0], args[1]),
        FD2PATH => fd2path(args[0], args[1], args[2]),
        DUP => dup(args[0], args[1]),
        EXEC => exec([args[0], args[1], args[2], args[3]], frame),
        PIPE => pipe(args[0]),
        BIND => bind(args[0], args[1], args[2], args[3], args[4]),
        UNMOUNT => unmount(args[0], args[1], args[2], args[3]),
        CREATE => create(args[0], args[1], args[2], args[3]),
        REMOVE => remove(args[0], args[1]),
        MOUNT => mount(args),
        WSTAT => wstat(args[0], args[1], args[2], args[3]),
        FWSTAT => fwstat(args[0], args[1], args[2]),
        NOTIFY => notify(args[0]),
        NOTED => noted(args[0], frame),
        ALARM => crate::proc::note::set_alarm(args[0]),
        SEGATTACH => segattach(args[0]),
        SEGDETACH => segdetach(args[0]),
        WAITWORD => wait_word(args[0], args[1], args[2]),
        WAKEWORD => wake_word(args[0], args[1]),
        _ => unknown(),
    }
}

/// Fail the running process's call: set its error string to `msg`, unless
/// that is [`ERR_SERVER`](crate::dev::ERR_SERVER), whose text is there already,
/// and return [`ERR`], the value a failed call returns.  Every failing call
/// comes back through here, so the `errstr` call always has the last
/// error the process met.
fn failed(msg: &str) -> u64 {
    if msg != crate::dev::ERR_SERVER {
        crate::proc::set_errstr(msg);
    }
    ERR
}

#[cfg(test)]
mod tests;
