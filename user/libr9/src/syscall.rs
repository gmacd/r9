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
