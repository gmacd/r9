//! The user program runtime: the entry point, the system call stubs, and
//! the panic handler.  A program links this library and defines `main`;
//! the kernel enters the program at [`_start`] with its stack already
//! ready, so the runtime sets up nothing.

#![no_std]
#![forbid(unsafe_op_in_unsafe_fn)]

mod syscall;

pub use syscall::{Forked, RFNOWAIT, RFPROC, await_child, brk, exits, nsec, rfork, sbrk, sleep};

unsafe extern "C" {
    fn main();
}

/// The entry point the kernel enters at: it sets up nothing the kernel has
/// not already, the stack is ready, so it calls the program's `main` and
/// then exits with an empty message, which is success.
#[unsafe(no_mangle)]
extern "C" fn _start() -> ! {
    // SAFETY: `main` is the program's own entry, defined in the program
    // that links this runtime; calling it is the runtime's whole work.
    unsafe { main() };
    exits("")
}

/// The panic handler: a panic ends the process with `panic` as the reason
/// its parent collects.
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    exits("panic")
}
