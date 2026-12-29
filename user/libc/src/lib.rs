//! The part of C's library that r9's C programs use, over libr9.  The headers are in `include`,
//! and `lib/cbuild` compiles the C.
//!
//! A program's Rust `main` calls [`run`] with the C one, which has another name, as `main` is
//! what libr9 calls.

#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, vec::Vec};
use core::ffi::{CStr, VaList, c_char, c_int};

mod memory;
mod stream;
mod text;

pub use stream::finish_rename;
use stream::print;

/// C's `main`.
pub type Main = unsafe extern "C" fn(argc: c_int, argv: *mut *mut c_char) -> c_int;

/// Call `main` with the program's arguments, and end with what it returns.
///
/// # Safety
///
/// `main` is a C program's, which keeps C's rules.
pub unsafe fn run(main: Main) -> ! {
    let (argc, argv) = arguments(libr9::args());
    // SAFETY: these are the arguments as C has them.
    exit(unsafe { main(argc, argv) })
}

/// `args` as C has them: their count, and a list of strings that ends in a null pointer.  They
/// stay until the program ends.
pub fn arguments<A: AsRef<str>>(args: impl Iterator<Item = A>) -> (c_int, *mut *mut c_char) {
    let mut argv = Vec::new();
    for arg in args {
        let mut bytes = Vec::from(arg.as_ref().as_bytes());
        bytes.push(0);
        argv.push(bytes.leak().as_mut_ptr().cast::<c_char>());
    }
    let argc = argv.len() as c_int;
    argv.push(core::ptr::null_mut());
    (argc, argv.leak().as_mut_ptr())
}

/// End the program, with its files written.  Its status is empty, which is success, for 0, and otherwise the number.
#[unsafe(no_mangle)]
pub extern "C" fn exit(status: c_int) -> ! {
    stream::flush_all();
    match status {
        0 => libr9::exits(""),
        _ => libr9::exits(&format!("{status}")),
    }
}

/// The value of a variable, or null if there is none.
///
/// # Safety
///
/// `name` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn getenv(name: *const c_char) -> *mut c_char {
    let mut value = [0; libr9::ENV_VALUE_MAX];
    // SAFETY: the caller's.
    let name = core::str::from_utf8(unsafe { text::bytes(name) });
    match name.ok().and_then(|name| libr9::getenv(name, &mut value).ok()) {
        Some(value) => [value, &[0]].concat().leak().as_mut_ptr().cast(),
        None => core::ptr::null_mut(),
    }
}

/// Arguments that C passed.
struct Passed<'a, 'b>(&'a mut VaList<'b>);

impl cformat::Args for Passed<'_, '_> {
    fn int(&mut self) -> i32 {
        // SAFETY: the format says that an int is next, as it does for the others below.
        unsafe { self.0.next_arg() }
    }

    fn long(&mut self) -> i64 {
        // SAFETY: as for `int`.
        unsafe { self.0.next_arg() }
    }

    fn double(&mut self) -> f64 {
        // SAFETY: as for `int`.
        unsafe { self.0.next_arg() }
    }

    fn pointer(&mut self) -> usize {
        // SAFETY: as for `int`.
        unsafe { self.0.next_arg::<*const u8>() as usize }
    }

    fn string(&mut self, limit: Option<usize>) -> &[u8] {
        // SAFETY: as for `int`.
        let text = unsafe { self.0.next_arg::<*const u8>() };
        if text.is_null() {
            // As other C libraries do, which never print a part of it.
            return if limit.is_none_or(|limit| limit >= 6) { b"(null)" } else { b"" };
        }
        let mut len = 0;
        // SAFETY: the string has a zero byte, or at least `limit` bytes.
        while limit.is_none_or(|limit| len < limit) && unsafe { *text.add(len) } != 0 {
            len += 1;
        }
        // SAFETY: these bytes were just read.
        unsafe { core::slice::from_raw_parts(text, len) }
    }
}

/// Write `format` with `args` by `write`, and return the length, or -1 if an int can't hold it.
///
/// # Safety
///
/// `format` is a C string, and `args` has what it says.
unsafe fn format_to(
    write: &mut dyn FnMut(&[u8]),
    format: *const c_char,
    args: &mut VaList,
) -> c_int {
    // SAFETY: the caller's.
    let format = unsafe { CStr::from_ptr(format) }.to_bytes();
    let len = cformat::format(write, format, &mut Passed(args));
    c_int::try_from(len).unwrap_or(-1)
}

/// # Safety
///
/// As C has it: `format` is a string, and `args` has what it says.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vprintf(format: *const c_char, mut args: VaList) -> c_int {
    // SAFETY: the caller's.
    unsafe { format_to(&mut print, format, &mut args) }
}

/// # Safety
///
/// As for [`vprintf`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn printf(format: *const c_char, args: ...) -> c_int {
    // SAFETY: the caller's.
    unsafe { vprintf(format, args) }
}

/// Write at most `len` bytes to `to`, the last of which is a zero byte, and return the length
/// that all of it has.
///
/// # Safety
///
/// As for [`vprintf`], and `to` has `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn vsnprintf(
    to: *mut c_char,
    len: usize,
    format: *const c_char,
    mut args: VaList,
) -> c_int {
    let mut at = 0;
    let mut write = |bytes: &[u8]| {
        let n = bytes.len().min(len.saturating_sub(1 + at));
        if n > 0 {
            // SAFETY: `to` has room for them before its last byte.
            unsafe { core::ptr::copy(bytes.as_ptr(), to.cast::<u8>().add(at), n) };
        }
        at += n;
    };
    // SAFETY: the caller's.
    let all = unsafe { format_to(&mut write, format, &mut args) };
    if len > 0 {
        // SAFETY: `at` is below `len`.
        unsafe { *to.add(at) = 0 };
    }
    all
}

/// # Safety
///
/// As for [`vsnprintf`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn snprintf(
    to: *mut c_char,
    len: usize,
    format: *const c_char,
    args: ...
) -> c_int {
    // SAFETY: the caller's.
    unsafe { vsnprintf(to, len, format, args) }
}

/// # Safety
///
/// `line` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn puts(line: *const c_char) -> c_int {
    // SAFETY: the caller's.
    print(unsafe { text::bytes(line) });
    print(b"\n");
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn putchar(byte: c_int) -> c_int {
    print(&[byte as u8]);
    c_int::from(byte as u8)
}

/// End the program as one that failed.
#[unsafe(no_mangle)]
pub extern "C" fn abort() -> ! {
    libr9::exits("abort")
}

/// # Safety
///
/// Both are C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn __assert_failed(
    what: *const c_char,
    file: *const c_char,
    line: c_int,
) -> ! {
    // SAFETY: the caller's.
    let (what, file) = unsafe { (text::bytes(what), text::bytes(file)) };
    let name = |bytes| core::str::from_utf8(bytes).unwrap_or("?");
    libr9::fail(name(file), format!("line {line}: {} does not hold", name(what)).as_str().into())
}

/// There is no shell that C can count on, so this always fails.
#[unsafe(no_mangle)]
pub extern "C" fn system(_: *const c_char) -> c_int {
    -1
}
