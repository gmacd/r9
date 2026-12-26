//! The system call path: the numbers of the calls and the dispatch the
//! machine calls with the number and up to six arguments, returning the
//! value for the user's x0.
//!
//! The convention on aarch64: the number comes in x8, the arguments in
//! x0-x5, the result in x0, and the call is an `svc #0`.  An unknown
//! number ends the process with `sys: bad syscall`.  Errors return -1;
//! the error string mechanism comes in M5.
//!
//! [`exits`] ends the process with the message it reads from user memory
//! as the reason its parent collects, so it never returns; the machine's
//! trap path runs the dispatch with the process's address space loaded,
//! which is what the checked user memory access reads through.

/// The number of the `exits` call, the first call: it ends the process
/// with the message at its first argument as the reason its parent
/// collects.
pub const EXITS: u64 = 0;

/// The most bytes the `exits` message carries.
const EXITS_MSG_LEN: usize = 64;

/// Dispatch the system call `number` with `args`, the arguments in the
/// user's x0-x5, and return the value for the user's x0.  An unknown
/// number ends the process with `sys: bad syscall`, and [`exits`] ends
/// the process with its message, so in this milestone the dispatch does
/// not return: both calls it knows end the process that made them.
pub fn dispatch(number: u64, args: [u64; 6]) -> u64 {
    match number {
        EXITS => exits(args[0]),
        _ => unknown(),
    }
}

/// End the running process with the message at `msg` as the reason its
/// parent collects: at most [`EXITS_MSG_LEN`] bytes read from user
/// memory, up to the null byte that ends them.  A null message pointer is
/// an empty message, which is success; a pointer that fails the checked
/// user memory access ends the process with `sys: bad address`.  This
/// never returns.
fn exits(msg: u64) -> u64 {
    if msg == 0 {
        crate::proc::user_died(crate::proc::DeathReason::default());
    }
    let mut buf = [0u8; EXITS_MSG_LEN];
    let len = match crate::umem::read_string(msg as usize, &mut buf) {
        Ok(len) => len,
        Err(_) => crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad address")),
    };
    crate::proc::user_died(crate::proc::DeathReason::from_bytes(&buf[..len]))
}

/// End the running process with `sys: bad syscall` as the reason its
/// parent collects: the number named no call.  This never returns.
fn unknown() -> u64 {
    crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad syscall"))
}
