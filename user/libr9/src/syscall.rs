//! The system call stubs: the raw calls the kernel's dispatch reads, with
//! the numbers from `lib/syscalls.rs`, the one file the kernel side
//! includes too, so the numbers cannot drift apart between the two sides.
//!
//! The convention on aarch64, the one the kernel's dispatch follows: the
//! number comes in x8, the arguments in x0-x5, the result in x0, and the
//! call is an `svc #0`.

use core::arch::asm;

include!("../../../lib/syscalls.rs");

/// End the process with `msg` as the reason its parent collects: the
/// kernel reads the message from this process's memory, its address in x0
/// and its byte length in x1, at most 64 bytes of it, so a longer message
/// is truncated.  A length of zero is an empty message, which is success.
/// This never returns: the kernel ends the process that made the call.
pub fn exits(msg: &str) -> ! {
    // SAFETY: the call is the kernel's convention: the `exits` number in
    // x8, the message's address in x0 and its length in x1, and an
    // `svc #0`.  The kernel ends the process, so the call does not
    // return; the loop is only for the machine that brings it back
    // anyway.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") EXITS => _,
            in("x0") msg.as_ptr(),
            in("x1") msg.len(),
            options(nostack)
        );
    }
    #[allow(clippy::empty_loop)]
    loop {}
}

/// What a fork left the caller: the child goes on from the call with 0,
/// the parent with the child's pid.
pub enum Forked {
    /// The caller is the child: a copy of the fork maker, going on from
    /// the call with 0.
    Child,
    /// The caller is the fork maker: it goes on from the call with the
    /// child's pid.
    Parent(u64),
}

/// Make a child of the running process with `flags`: with [`RFPROC`],
/// the child is a copy of the caller.  The child goes on from the call
/// with [`Forked::Child`], the caller with [`Forked::Parent`] holding
/// the child's pid.  A call the kernel refuses — flags it does not know,
/// or no room for the child — comes back as `None`: errors carry no
/// string until the error string mechanism, so there is nothing to say.
pub fn rfork(flags: u64) -> Option<Forked> {
    // SAFETY: the call is the kernel's convention: the `rfork` number in
    // x8, the flags in x0, and an `svc #0`; the result comes back in x0,
    // the same register the flags went in, so it is read as the call's
    // output.
    let result;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") RFORK => _,
            inlateout("x0") flags => result,
            options(nostack)
        );
    }
    match result {
        u64::MAX => None,
        0 => Some(Forked::Child),
        pid => Some(Forked::Parent(pid)),
    }
}

/// Wait for any child of the caller to exit and write its wait message
/// `<pid> <message>` — the pid in decimal, a space, and the child's
/// message — into `buf` as text, returning it; `None` when the caller has
/// no children, the message does not fit in `buf`, or the buffer fails
/// the kernel's checked copy-out.
pub fn await_child(buf: &mut [u8]) -> Option<&str> {
    // SAFETY: the call is the kernel's convention: the `await` number in
    // x8, the buffer's address in x0 and its length in x1, and an `svc
    // #0`; the message's length comes back in x0, the same register the
    // buffer's address went in, so it is read as the call's output.
    let n: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") AWAIT => _,
            inlateout("x0") buf.as_ptr() => n,
            in("x1") buf.len(),
            options(nostack)
        );
    }
    if n == u64::MAX {
        return None;
    }
    core::str::from_utf8(&buf[..n as usize]).ok()
}
