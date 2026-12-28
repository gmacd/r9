//! A program in C, which checks that C can be built and run: see `c/chello.c`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::ffi::{c_char, c_int};

unsafe extern "C" {
    fn chello_main(argc: c_int, argv: *mut *mut c_char) -> c_int;
}

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    // SAFETY: it is the C program's main.
    unsafe { libc::run(chello_main) }
}
