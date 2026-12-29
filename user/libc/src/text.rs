//! Strings, characters and numbers.  `memcpy`, `memset`, `strlen` and the like are in Rust's own
//! runtime.
//!
//! Every pointer is to a string that ends in a zero byte, unless a length says otherwise.

use core::ffi::{CStr, c_char, c_int, c_long};
use core::ptr;

use cformat::number;

use crate::memory::malloc;

/// The bytes of a string.
///
/// # Safety
///
/// `text` is a C string that stays as it is while the bytes are used.
pub unsafe fn bytes<'a>(text: *const c_char) -> &'a [u8] {
    // SAFETY: the caller's.
    unsafe { CStr::from_ptr(text) }.to_bytes()
}

/// Compare at most `len` bytes of two strings, each byte as `f` makes it.
///
/// # Safety
///
/// Each is a string or has `len` bytes.
unsafe fn compare(a: *const c_char, b: *const c_char, len: usize, f: fn(u8) -> u8) -> c_int {
    for i in 0..len {
        // SAFETY: neither string has ended before `i`.
        let (a, b) = unsafe { (f(*a.add(i).cast()), f(*b.add(i).cast())) };
        if a != b || a == 0 {
            return c_int::from(a) - c_int::from(b);
        }
    }
    0
}

/// # Safety
///
/// Both are C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strcmp(a: *const c_char, b: *const c_char) -> c_int {
    // SAFETY: the caller's.
    unsafe { compare(a, b, usize::MAX, |byte| byte) }
}

/// # Safety
///
/// Each is a C string or has `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strncmp(a: *const c_char, b: *const c_char, len: usize) -> c_int {
    // SAFETY: the caller's.
    unsafe { compare(a, b, len, |byte| byte) }
}

/// # Safety
///
/// Both are C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strcasecmp(a: *const c_char, b: *const c_char) -> c_int {
    // SAFETY: the caller's.
    unsafe { compare(a, b, usize::MAX, |byte| byte.to_ascii_lowercase()) }
}

/// # Safety
///
/// Each is a C string or has `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strncasecmp(a: *const c_char, b: *const c_char, len: usize) -> c_int {
    // SAFETY: the caller's.
    unsafe { compare(a, b, len, |byte| byte.to_ascii_lowercase()) }
}

/// The place in `text` that `at` gives, or null.
fn place(text: *const c_char, at: Option<usize>) -> *mut c_char {
    at.map_or(ptr::null_mut(), |at| text.wrapping_add(at).cast_mut())
}

/// # Safety
///
/// `text` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strchr(text: *const c_char, byte: c_int) -> *mut c_char {
    // SAFETY: the caller's.
    let mut all = unsafe { CStr::from_ptr(text) }.to_bytes_with_nul().iter();
    place(text, all.position(|&got| got == byte as u8))
}

/// # Safety
///
/// `text` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strrchr(text: *const c_char, byte: c_int) -> *mut c_char {
    // SAFETY: the caller's.
    let mut all = unsafe { CStr::from_ptr(text) }.to_bytes_with_nul().iter();
    place(text, all.rposition(|&got| got == byte as u8))
}

/// # Safety
///
/// Both are C strings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strstr(text: *const c_char, part: *const c_char) -> *mut c_char {
    // SAFETY: the caller's.
    let (all, part) = unsafe { (bytes(text), bytes(part)) };
    place(text, (0..=all.len()).find(|&at| all[at..].starts_with(part)))
}

/// Copy at most `len` bytes of a string, and fill what is left of them with zeros.
///
/// # Safety
///
/// `from` is a C string or has `len` bytes, and `to` has `len` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strncpy(to: *mut c_char, from: *const c_char, len: usize) -> *mut c_char {
    let mut has_ended = false;
    for i in 0..len {
        // SAFETY: `from` has not ended before `i`, and `to` has `len` bytes.
        unsafe {
            let byte = if has_ended { 0 } else { *from.add(i) };
            has_ended = byte == 0;
            *to.add(i) = byte;
        }
    }
    to
}

/// # Safety
///
/// `text` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strdup(text: *const c_char) -> *mut c_char {
    // SAFETY: the caller's.
    let from = unsafe { CStr::from_ptr(text) }.to_bytes_with_nul();
    let to = malloc(from.len());
    if !to.is_null() {
        // SAFETY: the block is new and has that length.
        unsafe { ptr::copy_nonoverlapping(from.as_ptr(), to, from.len()) };
    }
    to.cast()
}

/// Put where a number ended into `end`, unless that is null.
///
/// # Safety
///
/// `end` is null or can be written.
unsafe fn store_end(end: *mut *mut c_char, text: *const c_char, len: usize) {
    if !end.is_null() {
        // SAFETY: the caller's.
        unsafe { *end = text.wrapping_add(len).cast_mut() };
    }
}

/// # Safety
///
/// `text` is a C string, and `end` is null or can be written.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strtol(text: *const c_char, end: *mut *mut c_char, base: c_int) -> c_long {
    // SAFETY: the caller's.
    unsafe {
        let (n, len) = number::integer(bytes(text), u32::try_from(base).unwrap_or(1));
        store_end(end, text, len);
        n
    }
}

/// # Safety
///
/// As for [`strtol`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strtod(text: *const c_char, end: *mut *mut c_char) -> f64 {
    // SAFETY: the caller's.
    unsafe {
        let (x, len) = number::double(bytes(text));
        store_end(end, text, len);
        x
    }
}

/// # Safety
///
/// `text` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn atoi(text: *const c_char) -> c_int {
    // SAFETY: the caller's.
    number::integer(unsafe { bytes(text) }, 10).0 as c_int
}

/// # Safety
///
/// `text` is a C string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn atof(text: *const c_char) -> f64 {
    // SAFETY: the caller's.
    number::double(unsafe { bytes(text) }).0
}

/// # Safety
///
/// Both are C strings, and there is a pointer to an int for each conversion.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sscanf(
    text: *const c_char,
    format: *const c_char,
    mut args: ...
) -> c_int {
    // SAFETY: the caller's.
    unsafe { number::scan(bytes(text), bytes(format), &mut |n| *args.next_arg::<*mut c_int>() = n) }
}

/// The byte that `byte` is, if it is one.
fn is(byte: c_int, f: fn(&u8) -> bool) -> c_int {
    u8::try_from(byte).is_ok_and(|byte| f(&byte)).into()
}

#[unsafe(no_mangle)]
pub extern "C" fn isspace(byte: c_int) -> c_int {
    is(byte, |byte| matches!(byte, b' ' | b'\t'..=b'\r'))
}

#[unsafe(no_mangle)]
pub extern "C" fn isdigit(byte: c_int) -> c_int {
    is(byte, u8::is_ascii_digit)
}

#[unsafe(no_mangle)]
pub extern "C" fn isalpha(byte: c_int) -> c_int {
    is(byte, u8::is_ascii_alphabetic)
}

#[unsafe(no_mangle)]
pub extern "C" fn isprint(byte: c_int) -> c_int {
    is(byte, |byte| matches!(byte, b' '..=b'~'))
}

#[unsafe(no_mangle)]
pub extern "C" fn toupper(byte: c_int) -> c_int {
    u8::try_from(byte).map_or(byte, |byte| byte.to_ascii_uppercase().into())
}

#[unsafe(no_mangle)]
pub extern "C" fn tolower(byte: c_int) -> c_int {
    u8::try_from(byte).map_or(byte, |byte| byte.to_ascii_lowercase().into())
}

#[unsafe(no_mangle)]
pub extern "C" fn abs(n: c_int) -> c_int {
    n.wrapping_abs()
}

#[unsafe(no_mangle)]
pub extern "C" fn fabs(x: f64) -> f64 {
    x.abs()
}
