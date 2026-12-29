//! Numbers read from text: `strtol`, `strtod` and `sscanf`.

/// The length of the blanks that `text` starts with, as C's `isspace` has them.
fn blanks(text: &[u8]) -> usize {
    text.iter().take_while(|byte| matches!(byte, b' ' | b'\t'..=b'\r')).count()
}

/// The sign that `text` starts with: whether it is a minus, and its length.
fn sign(text: &[u8]) -> (bool, usize) {
    match text.first() {
        Some(b'-') => (true, 1),
        Some(b'+') => (false, 1),
        _ => (false, 0),
    }
}

/// C's `strtol` in `base`, which is 0 for one that the text says: the number, which stops at
/// the ends of its range, and the length read, which is 0 if there is no number.
pub fn integer(text: &[u8], base: u32) -> (i64, usize) {
    if base == 1 || base > 36 {
        return (0, 0);
    }
    let mut at = blanks(text);
    let (is_negative, len) = sign(&text[at..]);
    at += len;
    let digit = |at: usize, base: u32| {
        text.get(at).and_then(|&byte| char::from(byte).to_digit(base)).map(i128::from)
    };
    let has_prefix = text.get(at) == Some(&b'0')
        && matches!(text.get(at + 1), Some(b'x' | b'X'))
        && digit(at + 2, 16).is_some();
    let base = match (base, has_prefix) {
        (0 | 16, true) => {
            at += 2;
            16
        }
        (0, _) if text.get(at) == Some(&b'0') => 8,
        (0, _) => 10,
        _ => base,
    };
    let start = at;
    let mut n = 0i128;
    while let Some(value) = digit(at, base) {
        n = (n * i128::from(base) + value).min(1 << 64);
        at += 1;
    }
    if at == start {
        return (0, 0);
    }
    let n = if is_negative { -n } else { n };
    (n.clamp(i64::MIN.into(), i64::MAX.into()) as i64, at)
}

/// C's `strtod` for decimal numbers: the number, and the length read, which is 0 if there is
/// none.
pub fn double(text: &[u8]) -> (f64, usize) {
    let start = blanks(text);
    let mut at = start + sign(&text[start..]).1;
    let digits = |at: usize| {
        text.get(at..).unwrap_or(b"").iter().take_while(|byte| byte.is_ascii_digit()).count()
    };
    let whole = digits(at);
    at += whole;
    if text.get(at) == Some(&b'.') {
        let after = digits(at + 1);
        if whole + after == 0 {
            return (0.0, 0);
        }
        at += 1 + after;
    } else if whole == 0 {
        return (0.0, 0);
    }
    if let Some(b'e' | b'E') = text.get(at) {
        let len = sign(&text[at + 1..]).1;
        let exponent = digits(at + 1 + len);
        if exponent > 0 {
            at += 1 + len + exponent;
        }
    }
    let number = core::str::from_utf8(&text[start..at]).ok().and_then(|text| text.parse().ok());
    number.map_or((0.0, 0), |number| (number, at))
}

/// Read `text` as `format` says, and give each number to `store`.  Return how many there were,
/// or -1 if the text ended before the first.  There are the conversions `d i u o x X`, of an
/// `int` and without a width; at any other the reading ends.
pub fn scan(text: &[u8], format: &[u8], store: &mut dyn FnMut(i32)) -> i32 {
    let (mut text, mut format) = (text, format);
    let mut count = 0;
    while let Some((&byte, rest)) = format.split_first() {
        let skipped = blanks(format);
        if skipped > 0 {
            text = &text[blanks(text)..];
            format = &format[skipped..];
            continue;
        }
        if byte != b'%' {
            match text.split_first() {
                None if count == 0 => return -1,
                Some((&got, after)) if got == byte => (text, format) = (after, rest),
                _ => return count,
            }
            continue;
        }
        let base = match rest.first() {
            Some(b'd' | b'u') => 10,
            Some(b'i') => 0,
            Some(b'o') => 8,
            Some(b'x' | b'X') => 16,
            _ => return count,
        };
        if count == 0 && blanks(text) == text.len() {
            return -1;
        }
        let (n, len) = integer(text, base);
        // To `scanf`, unlike `strtol`, 0x without digits is the start of a number that then fails.
        let is_cut = matches!(base, 0 | 16)
            && matches!(text[..len], [.., b'0'])
            && matches!(text.get(len), Some(b'x' | b'X'))
            && text[..len].iter().filter(|byte| byte.is_ascii_hexdigit()).count() == 1;
        if len == 0 || is_cut {
            return count;
        }
        store(n as i32);
        count += 1;
        (text, format) = (&text[len..], &rest[1..]);
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::{CString, c_char, c_int, c_long};

    unsafe extern "C" {
        fn strtol(text: *const c_char, end: *mut *mut c_char, base: c_int) -> c_long;
        fn strtod(text: *const c_char, end: *mut *mut c_char) -> f64;
        fn sscanf(text: *const c_char, format: *const c_char, ...) -> c_int;
    }

    const NUMBERS: &[&str] = &[
        "",
        " ",
        "0",
        "7",
        "-7",
        "+7",
        "- 7",
        "--7",
        "  42abc",
        "\t\n12",
        "010",
        "08",
        "0x1F",
        "0X1f",
        "0x",
        "0xg",
        "-0x10",
        "1e5",
        "zz",
        "9223372036854775807",
        "9223372036854775808",
        "-9223372036854775808",
        "-9999999999999999999999",
        "99999999999999999999999999999999999999999",
        "4294967295",
        "1.5",
        ".5",
        "5.",
        ".",
        "-.5e",
        "1e+",
        "1e-3x",
        "2.5E2",
        "e5",
        "1.7976931348623157e308",
        "1e999",
        "4.9e-324",
        "0.1",
        "123456789012345678901234567890",
        "+.",
        "-0",
    ];

    #[test]
    #[cfg_attr(miri, ignore = "calls the C library")]
    fn numbers_are_as_the_hosts() {
        for text in NUMBERS {
            let c = CString::new(*text).unwrap();
            let mut end = core::ptr::null_mut();
            for base in [0, 2, 8, 10, 16, 36] {
                // SAFETY: the text has a zero byte, and `end` is written.
                let n = unsafe { strtol(c.as_ptr(), &mut end, base) };
                let len = end as usize - c.as_ptr() as usize;
                // Newer C libraries read 0b as a prefix, which isn't in C17.
                assert_eq!(integer(text.as_bytes(), base as u32), (n, len), "{text:?} in {base}");
            }
            // SAFETY: as above.
            let x = unsafe { strtod(c.as_ptr(), &mut end) };
            let len = end as usize - c.as_ptr() as usize;
            // Hexadecimal floats are not read.
            if !text.to_lowercase().contains("0x") {
                let (got, got_len) = double(text.as_bytes());
                assert_eq!((got.to_bits(), got_len), (x.to_bits(), len), "{text:?}");
            }
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "calls the C library")]
    fn scans_are_as_the_hosts() {
        let formats = [" 0x%x", " 0X%x", " 0%o", " %d", "%x", "%i", "%d,%d", "a%d", "%u %u", "x"];
        let texts =
            ["0x1f", " 0X1F", "017", "-12", "3,4", "3 , 4", "a5", "ab", "0x", "9 8", "q", "08"];
        for format in formats {
            for text in NUMBERS.iter().chain(&texts) {
                if text.len() > 9 {
                    continue; // What doesn't fit an int is not defined.
                }
                let (mut got, mut want) = (Vec::new(), [0i32; 2]);
                let count = scan(text.as_bytes(), format.as_bytes(), &mut |n| got.push(n));
                let (text_c, format_c) =
                    (CString::new(*text).unwrap(), CString::new(format).unwrap());
                let [a, b] = &mut want;
                // SAFETY: no format has more than two numbers.
                let n = unsafe {
                    sscanf(text_c.as_ptr(), format_c.as_ptr(), a as *mut i32, b as *mut i32)
                };
                assert_eq!(count, n, "{text:?} by {format:?}");
                assert_eq!(got, want[..n.max(0) as usize], "{text:?} by {format:?}");
            }
        }
    }
}
