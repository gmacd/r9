use super::*;
use std::ffi::{CString, c_char, c_int};

#[derive(Clone, Copy, Debug)]
enum Arg {
    Int(i32),
    Long(i64),
    Double(f64),
    Text(&'static str),
    Pointer(usize),
}

use Arg::{Double, Int, Long, Pointer, Text};

struct List<'a>(core::slice::Iter<'a, Arg>);

impl Args for List<'_> {
    fn int(&mut self) -> i32 {
        match self.0.next() {
            Some(Int(n)) => *n,
            other => panic!("{other:?} is no int"),
        }
    }

    fn long(&mut self) -> i64 {
        match self.0.next() {
            Some(Long(n)) => *n,
            other => panic!("{other:?} is no long"),
        }
    }

    fn double(&mut self) -> f64 {
        match self.0.next() {
            Some(Double(x)) => *x,
            other => panic!("{other:?} is no double"),
        }
    }

    fn pointer(&mut self) -> usize {
        match self.0.next() {
            Some(Pointer(at)) => *at,
            other => panic!("{other:?} is no pointer"),
        }
    }

    fn string(&mut self, limit: Option<usize>) -> &[u8] {
        match self.0.next() {
            Some(Text(text)) => &text.as_bytes()[..limit.unwrap_or(text.len()).min(text.len())],
            other => panic!("{other:?} is no string"),
        }
    }
}

fn ours(text: &str, args: &[Arg]) -> String {
    let (mut got, mut list) = (Vec::new(), List(args.iter()));
    let len = format(&mut |bytes| got.extend(bytes), text.as_bytes(), &mut list);
    assert_eq!(len, got.len());
    assert!(list.0.next().is_none(), "{text}: an argument is left");
    String::from_utf8(got).unwrap()
}

unsafe extern "C" {
    fn snprintf(to: *mut c_char, len: usize, format: *const c_char, ...) -> c_int;
}

/// What the C library of the host makes of it.
fn theirs(text: &str, args: &[Arg]) -> String {
    let format = CString::new(text).unwrap();
    let mut to = vec![0u8; 4096];
    let (at, len, format) = (to.as_mut_ptr().cast(), to.len(), format.as_ptr());
    // SAFETY: the callers give the types that the format has, and `to` has `len` bytes.
    let len = unsafe {
        match *args {
            [] => snprintf(at, len, format),
            [Int(a)] => snprintf(at, len, format, a),
            [Long(a)] => snprintf(at, len, format, a),
            [Double(a)] => snprintf(at, len, format, a),
            [Pointer(a)] => snprintf(at, len, format, a),
            [Text(a)] => {
                let a = CString::new(a).unwrap();
                snprintf(at, len, format, a.as_ptr())
            }
            [Int(a), Int(b)] => snprintf(at, len, format, a, b),
            [Int(a), Double(b)] => snprintf(at, len, format, a, b),
            [Int(a), Int(b), Int(c)] => snprintf(at, len, format, a, b, c),
            [Int(a), Int(b), Double(c)] => snprintf(at, len, format, a, b, c),
            _ => panic!("no such call"),
        }
    };
    to.truncate(len as usize);
    String::from_utf8(to).unwrap()
}

#[track_caller]
fn check(text: &str, args: &[Arg]) {
    assert_eq!(ours(text, args), theirs(text, args), "{text:?} of {args:?}");
}

/// Every set of flags, with some widths and precisions.
fn each_spec(mut f: impl FnMut(&str)) {
    for flags in 0..32 {
        let flags: String =
            "-+ #0".chars().enumerate().filter(|(i, _)| flags >> i & 1 == 1).map(|f| f.1).collect();
        for width in ["", "1", "12"] {
            for precision in ["", ".", ".0", ".1", ".3", ".9"] {
                f(&format!("%{flags}{width}{precision}"));
            }
        }
    }
}

#[test]
#[cfg_attr(miri, ignore = "calls the C library")]
fn integers_are_as_the_hosts() {
    each_spec(|spec| {
        for kind in ["d", "i", "u", "o", "x", "X"] {
            for n in [0, 1, -1, 8, 255, -128, 65535, 1_234_567, i32::MIN, i32::MAX] {
                for size in ["", "h", "hh"] {
                    check(&format!("{spec}{size}{kind}"), &[Int(n)]);
                }
            }
            for n in [0, 1, -1, 1 << 40, i64::MIN, i64::MAX] {
                for size in ["l", "ll", "z", "j", "t"] {
                    check(&format!("{spec}{size}{kind}"), &[Long(n)]);
                }
            }
        }
    });
}

/// Whether `%g` of `x` is a power of ten with an exponent only because it is rounded.  With `#`
/// glibc then leaves out the zeros, which the C standard keeps.
fn rounds_up_to_a_power(text: &str, x: f64) -> bool {
    let plain = ours(&text.replace('#', ""), &[Double(x)]).to_lowercase();
    let digits = plain.trim().trim_start_matches(['+', '-', '0']);
    text.ends_with(['g', 'G']) && digits.starts_with("1e") && x.abs().log10().fract() != 0.0
}

#[test]
fn zeros_are_kept_after_rounding_up() {
    assert_eq!(ours("%#g", &[Double(999999.5)]), "1.00000e+06");
    assert_eq!(ours("%#.3g", &[Double(9995.0)]), "1.00e+04");
}

#[test]
#[cfg_attr(miri, ignore = "calls the C library")]
fn floats_are_as_the_hosts() {
    let numbers = [
        0.0,
        -0.0,
        1.0,
        -1.5,
        0.5,
        2.5,
        9.995,
        99999.95,
        999999.5,
        1e6,
        123456789.0,
        0.0001,
        0.00001234,
        1e-10,
        1e22,
        1.0 / 3.0,
        f64::MAX,
        f64::MIN_POSITIVE,
        5e-324,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ];
    each_spec(|spec| {
        for kind in ["f", "F", "e", "E", "g", "G"] {
            for x in numbers {
                let text = format!("{spec}{kind}");
                if !(spec.contains('#') && rounds_up_to_a_power(&text, x)) {
                    check(&text, &[Double(x)]);
                }
            }
        }
    });
}

#[test]
#[cfg_attr(miri, ignore = "calls the C library")]
fn text_and_the_rest_are_as_the_hosts() {
    for spec in ["", "8", "-8", ".2", "8.2", "-8.2", ".0", "."] {
        check(&format!("[%{spec}s]"), &[Text("abcde")]);
        check(&format!("[%{spec}s]"), &[Text("")]);
    }
    for spec in ["", "5", "-5"] {
        check(&format!("[%{spec}c]"), &[Int(65)]);
        check(&format!("[%{spec}p]"), &[Pointer(0xabc)]);
        check(&format!("[%{spec}p]"), &[Pointer(0)]);
    }
    check("100%% of it", &[]);
    check("nothing", &[]);
    check("", &[]);
    check("%*d|", &[Int(7), Int(42)]);
    check("%*d|", &[Int(-7), Int(42)]);
    check("%.*d|", &[Int(5), Int(42)]);
    check("%.*d|", &[Int(-5), Int(42)]);
    check("%*.*d|", &[Int(9), Int(4), Int(-42)]);
    check("%*.*f|", &[Int(12), Int(2), Double(2.0 / 3.0)]);
    check("%.*f|", &[Int(1), Double(0.25)]);
}

/// The precision is above what is worked out: the zeros are only counted.
#[test]
fn a_long_precision_ends_in_zeros() {
    let text = ours("%.400f", &[Double(0.5)]);
    assert_eq!(text.len(), 402);
    assert!(text.starts_with("0.5000") && text.ends_with("0000"));
    let text = ours("%-420.400e|", &[Double(0.5)]);
    assert!(text.starts_with("5.0") && text.trim_end_matches([' ', '|']).ends_with("0e-01"));
    assert_eq!(text.len(), 421);
}

#[test]
fn what_is_no_conversion_is_copied() {
    for text in ["%", "50% k", "%y", "%-", "%5.", "%l", "%n", "a%"] {
        assert_eq!(ours(text, &[]), text);
    }
    assert_eq!(ours("%y%d", &[Int(3)]), "%y3");
}
