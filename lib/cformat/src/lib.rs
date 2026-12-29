//! The formats of C's `printf`, without the printing or C's way to pass arguments, and the reading
//! of numbers.
//!
//! There are the conversions `d i u o x X c s p f F e E g G %`, all flags, widths and
//! precisions, and the lengths `hh h l ll j z t`.  `long` has 64 bits.  A conversion that isn't
//! one of these is copied as it is, and takes no argument.

#![cfg_attr(not(test), no_std)]
#![cfg_attr(not(test), forbid(unsafe_code))]

pub mod number;

use core::fmt::{self, Write as _};

/// The arguments, each taken as the type that the format says it has.
pub trait Args {
    fn int(&mut self) -> i32;
    fn long(&mut self) -> i64;
    fn double(&mut self) -> f64;
    fn pointer(&mut self) -> usize;

    /// The bytes of a string up to its zero byte, or `limit` of them if that comes first.
    fn string(&mut self, limit: Option<usize>) -> &[u8];
}

/// The longest number before it is padded: the largest `double` has 309 digits, and a precision
/// above [`MOST_DIGITS`] is filled with zeros.
const NUMBER_LEN: usize = 512;

/// The most digits after the point that are worked out.
const MOST_DIGITS: usize = 180;

/// Bytes on the stack, for a number.  What doesn't fit is an error.
struct Buffer {
    bytes: [u8; NUMBER_LEN],
    len: usize,
}

impl Buffer {
    fn new() -> Buffer {
        Buffer { bytes: [0; NUMBER_LEN], len: 0 }
    }

    fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl fmt::Write for Buffer {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let room = self.bytes.get_mut(self.len..self.len + text.len()).ok_or(fmt::Error)?;
        room.copy_from_slice(text.as_bytes());
        self.len += text.len();
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct Spec {
    is_left: bool,
    has_plus: bool,
    has_space: bool,
    is_alternate: bool,
    has_zeros: bool,
    width: usize,
    precision: Option<usize>,
}

/// How long an integer is.
#[derive(Clone, Copy)]
enum Size {
    Char,
    Short,
    Int,
    Long,
}

/// The output, and how much went there.
struct Out<'a> {
    write: &'a mut dyn FnMut(&[u8]),
    len: usize,
}

impl Out<'_> {
    fn bytes(&mut self, bytes: &[u8]) {
        if !bytes.is_empty() {
            (self.write)(bytes);
            self.len += bytes.len();
        }
    }

    fn fill(&mut self, byte: u8, mut count: usize) {
        let piece = [byte; 32];
        while count > 0 {
            let n = count.min(piece.len());
            self.bytes(&piece[..n]);
            count -= n;
        }
    }

    /// Write a field: `prefix`, `zeros` zeros, `body`, `more` zeros and `tail`, padded to the
    /// width.  The padding is of zeros after the prefix when `pads_zeros`.
    fn field(&mut self, spec: &Spec, pads_zeros: bool, parts: Parts) {
        let Parts { prefix, zeros, body, more, tail } = parts;
        let len = prefix.len() + zeros + body.len() + more + tail.len();
        let pad = spec.width.saturating_sub(len);
        let pads_zeros = pads_zeros && spec.has_zeros && !spec.is_left;
        if !spec.is_left && !pads_zeros {
            self.fill(b' ', pad);
        }
        self.bytes(prefix);
        self.fill(b'0', zeros + if pads_zeros { pad } else { 0 });
        self.bytes(body);
        self.fill(b'0', more);
        self.bytes(tail);
        if spec.is_left {
            self.fill(b' ', pad);
        }
    }
}

#[derive(Default)]
struct Parts<'a> {
    prefix: &'a [u8],
    zeros: usize,
    body: &'a [u8],
    more: usize,
    tail: &'a [u8],
}

/// Write `format` with `args` in it by `write`, piece by piece, and return the length of it all.
pub fn format(write: &mut dyn FnMut(&[u8]), format: &[u8], args: &mut impl Args) -> usize {
    let mut out = Out { write, len: 0 };
    let mut rest = format;
    while let Some(at) = rest.iter().position(|&byte| byte == b'%') {
        out.bytes(&rest[..at]);
        let from = &rest[at..];
        rest = match conversion(&mut out, &from[1..], args) {
            Some(rest) => rest,
            None => {
                out.bytes(b"%");
                &from[1..]
            }
        };
    }
    out.bytes(rest);
    out.len
}

/// Take a number in decimal off the front of `text`.
fn number(text: &mut &[u8]) -> usize {
    let mut n = 0usize;
    while let [digit @ b'0'..=b'9', rest @ ..] = *text {
        n = n.saturating_mul(10).saturating_add(usize::from(digit - b'0'));
        *text = rest;
    }
    n.min(i32::MAX as usize)
}

/// Do the conversion at the start of `text`, which is after the `%`, and return what follows it.
/// If it is none, nothing is written.
fn conversion<'a>(out: &mut Out, text: &'a [u8], args: &mut impl Args) -> Option<&'a [u8]> {
    if !is_known(text) {
        return None;
    }
    let mut rest = text;
    let mut spec = Spec::default();
    while let [flag, after @ ..] = rest {
        match flag {
            b'-' => spec.is_left = true,
            b'+' => spec.has_plus = true,
            b' ' => spec.has_space = true,
            b'#' => spec.is_alternate = true,
            b'0' => spec.has_zeros = true,
            _ => break,
        }
        rest = after;
    }
    if let [b'*', after @ ..] = rest {
        let width = args.int();
        spec.is_left |= width < 0;
        spec.width = width.unsigned_abs() as usize;
        rest = after;
    } else {
        spec.width = number(&mut rest);
    }
    if let [b'.', after @ ..] = rest {
        rest = after;
        if let [b'*', after @ ..] = rest {
            spec.precision = usize::try_from(args.int()).ok();
            rest = after;
        } else {
            spec.precision = Some(number(&mut rest));
        }
    }
    let (size, after) = size(rest);
    let (&kind, after) = after.split_first()?;
    match kind {
        b'%' => out.bytes(b"%"),
        b'c' => {
            let byte = args.int() as u8;
            out.field(&spec, false, Parts { body: &[byte], ..Parts::default() });
        }
        b's' => {
            let body = args.string(spec.precision);
            out.field(&spec, false, Parts { body, ..Parts::default() });
        }
        b'd' | b'i' => {
            let n = match size {
                Size::Char => i64::from(args.int() as i8),
                Size::Short => i64::from(args.int() as i16),
                Size::Int => i64::from(args.int()),
                Size::Long => args.long(),
            };
            integer(out, &spec, sign(&spec, n < 0), n.unsigned_abs(), b'd');
        }
        b'u' | b'o' | b'x' | b'X' => {
            let n = match size {
                Size::Char => u64::from(args.int() as u8),
                Size::Short => u64::from(args.int() as u16),
                Size::Int => u64::from(args.int() as u32),
                Size::Long => args.long() as u64,
            };
            integer(out, &spec, b"", n, kind);
        }
        b'p' => {
            let spec = Spec { is_alternate: true, ..spec };
            match args.pointer() {
                0 => out.field(&spec, false, Parts { body: b"(nil)", ..Parts::default() }),
                at => integer(out, &spec, b"", at as u64, b'x'),
            }
        }
        _ => float(out, &spec, args.double(), kind),
    }
    Some(after)
}

/// The length at the start of `text`, and what follows it.
fn size(text: &[u8]) -> (Size, &[u8]) {
    match text {
        [b'h', b'h', rest @ ..] => (Size::Char, rest),
        [b'h', rest @ ..] => (Size::Short, rest),
        [b'l', b'l', rest @ ..] | [b'l' | b'j' | b'z' | b't', rest @ ..] => (Size::Long, rest),
        _ => (Size::Int, text),
    }
}

/// Whether `text`, after its `%`, is a whole conversion that there is.
fn is_known(text: &[u8]) -> bool {
    let skip = |text: &mut &[u8], set: &[u8]| {
        let len = text.iter().take_while(|byte| set.contains(byte)).count();
        *text = &text[len..];
    };
    let count = |text: &mut &[u8]| match *text {
        [b'*', rest @ ..] => *text = rest,
        _ => skip(text, b"0123456789"),
    };
    let mut rest = text;
    skip(&mut rest, b"-+ #0");
    count(&mut rest);
    if let [b'.', after @ ..] = rest {
        rest = after;
        count(&mut rest);
    }
    size(rest).1.first().is_some_and(|kind| b"diuoxXcspfFeEgG%".contains(kind))
}

fn sign(spec: &Spec, is_negative: bool) -> &'static [u8] {
    match (is_negative, spec.has_plus, spec.has_space) {
        (true, ..) => b"-",
        (_, true, _) => b"+",
        (_, _, true) => b" ",
        _ => b"",
    }
}

fn integer(out: &mut Out, spec: &Spec, sign: &[u8], n: u64, kind: u8) {
    let mut digits = Buffer::new();
    // The digits of 64 bits always fit.
    let _ = match kind {
        b'o' => write!(digits, "{n:o}"),
        b'x' => write!(digits, "{n:x}"),
        b'X' => write!(digits, "{n:X}"),
        _ => write!(digits, "{n}"),
    };
    let body = if n == 0 && spec.precision == Some(0) { b"" } else { digits.bytes() };
    let mut zeros = spec.precision.unwrap_or(0).saturating_sub(body.len());
    if kind == b'o' && spec.is_alternate && zeros == 0 && body.first() != Some(&b'0') {
        zeros = 1;
    }
    let prefix = match kind {
        b'x' if spec.is_alternate && n != 0 => b"0x",
        b'X' if spec.is_alternate && n != 0 => b"0X",
        _ => sign,
    };
    out.field(spec, spec.precision.is_none(), Parts { prefix, zeros, body, ..Parts::default() });
}

fn float(out: &mut Out, spec: &Spec, x: f64, kind: u8) {
    let is_upper = kind.is_ascii_uppercase();
    let prefix = sign(spec, x.is_sign_negative());
    let x = x.abs();
    if !x.is_finite() {
        let body = match (x.is_nan(), is_upper) {
            (true, false) => b"nan",
            (true, true) => b"NAN",
            (false, false) => b"inf",
            (false, true) => b"INF",
        };
        return out.field(spec, false, Parts { prefix, body, ..Parts::default() });
    }
    let precision = spec.precision.unwrap_or(6);
    let mut text = Buffer::new();
    let mut tail = Buffer::new();
    let mut more;
    match kind.to_ascii_lowercase() {
        b'f' => {
            more = fixed(&mut text, x, precision);
            if precision == 0 && spec.is_alternate {
                let _ = text.write_str(".");
            }
        }
        b'e' => {
            let exponent;
            (exponent, more) = scientific(&mut text, x, precision);
            if precision == 0 && spec.is_alternate {
                let _ = text.write_str(".");
            }
            write_exponent(&mut tail, exponent, is_upper);
        }
        _ => {
            let precision = precision.max(1);
            // The exponent is that of the number once it is rounded.
            let (exponent, _) = scientific(&mut Buffer::new(), x, precision - 1);
            let is_fixed = exponent >= -4 && (exponent as i64) < precision as i64;
            let after = if is_fixed {
                let after = (precision as i64 - 1 - i64::from(exponent)) as usize;
                more = fixed(&mut text, x, after);
                after
            } else {
                more = scientific(&mut text, x, precision - 1).1;
                write_exponent(&mut tail, exponent, is_upper);
                precision - 1
            };
            if spec.is_alternate {
                if after == 0 {
                    let _ = text.write_str(".");
                }
            } else {
                more = 0;
                if after > 0 {
                    while text.bytes().last() == Some(&b'0') {
                        text.len -= 1;
                    }
                    if text.bytes().last() == Some(&b'.') {
                        text.len -= 1;
                    }
                }
            }
        }
    }
    let parts = Parts { prefix, body: text.bytes(), more, tail: tail.bytes(), ..Parts::default() };
    out.field(spec, true, parts);
}

/// Write `x` with `precision` digits after the point, and return how many zeros are missing.
fn fixed(text: &mut Buffer, x: f64, precision: usize) -> usize {
    let digits = precision.min(MOST_DIGITS);
    // 309 digits, the point and MOST_DIGITS more always fit.
    let _ = write!(text, "{x:.digits$}");
    precision - digits
}

/// Write `x` as a digit and `precision` more after a point, and return its exponent and how many
/// zeros are missing.
fn scientific(text: &mut Buffer, x: f64, precision: usize) -> (i32, usize) {
    let digits = precision.min(MOST_DIGITS);
    let _ = write!(text, "{x:.digits$e}");
    let at = text.bytes().iter().position(|&byte| byte == b'e').unwrap_or(text.len);
    let exponent = text.bytes().get(at + 1..).unwrap_or(b"");
    let exponent = core::str::from_utf8(exponent).ok().and_then(|text| text.parse().ok());
    text.len = at;
    (exponent.unwrap_or(0), precision - digits)
}

fn write_exponent(tail: &mut Buffer, exponent: i32, is_upper: bool) {
    let letter = if is_upper { 'E' } else { 'e' };
    let sign = if exponent < 0 { '-' } else { '+' };
    let _ = write!(tail, "{letter}{sign}{:02}", exponent.unsigned_abs());
}

#[cfg(test)]
mod tests;
