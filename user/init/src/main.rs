//! The first user program: it exits with a message, the reason its parent
//! collects.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The program's greeting: one of two messages.  The choice is opaque to
/// the compiler, so both literals stay in the program's read-only data,
/// which holds them side by side with nothing between them.
fn greeting() -> &'static str {
    if core::hint::black_box(0) == 0 { "hello from user mode" } else { "goodbye from user mode" }
}

/// The program's main: the runtime's `_start` calls it, and it ends the
/// process with the greeting, so it never returns.
#[unsafe(no_mangle)]
extern "C" fn main() {
    libr9::exits(greeting())
}
