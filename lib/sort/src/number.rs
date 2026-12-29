//! Numbers and months at the start of a key.

use core::cmp::Ordering;

use crate::character::{blanks, length_of};

const MONTHS: [&[u8; 3]; 12] = [
    b"JAN", b"FEB", b"MAR", b"APR", b"MAY", b"JUN", b"JUL", b"AUG", b"SEP", b"OCT", b"NOV", b"DEC",
];

/// The month whose first three letters `key` starts with after its blanks, from 1, or 0 when
/// that is none.
pub fn month(key: &[u8]) -> usize {
    let key = &key[blanks(key)..];
    let name = &key[..length_of(key, 3)];
    let place = MONTHS.iter().position(|month| name.eq_ignore_ascii_case(*month));
    place.map_or(0, |place| place + 1)
}

/// A decimal number as it is written, with any count of digits, so that no two that differ are
/// taken for equal.
#[derive(Clone, Copy)]
pub struct Number<'a> {
    /// -1, 0 or 1.
    sign: i8,
    /// The power of ten that the first digit counts.
    power: i64,
    /// The digits from the first that is not 0, with the point if it is among them.
    digits: &'a [u8],
}

impl<'a> Number<'a> {
    /// The number that `key` starts with after its blanks, or 0 when there is none.  An exponent
    /// is part of it only when `has_exponent`.
    pub fn parse(key: &'a [u8], has_exponent: bool) -> Number<'a> {
        let key = &key[blanks(key)..];
        let (sign, key) = match key.first() {
            Some(b'-') => (-1, &key[1..]),
            Some(b'+') => (1, &key[1..]),
            _ => (1, key),
        };
        let digits = |bytes: &[u8]| bytes.iter().take_while(|byte| byte.is_ascii_digit()).count();
        let whole = digits(key);
        let part = match key.get(whole) {
            Some(b'.') => 1 + digits(&key[whole + 1..]),
            _ => 0,
        };
        let (number, rest) = key.split_at(whole + part);
        let Some(first) = number.iter().position(|byte| matches!(byte, b'1'..=b'9')) else {
            return Number { sign: 0, power: 0, digits: b"" };
        };
        let power = whole as i64 - first as i64 - i64::from(first < whole);
        let exponent = if has_exponent { exponent(rest) } else { 0 };
        Number { sign, power: power.saturating_add(exponent), digits: &number[first..] }
    }

    /// The order by value.
    pub fn compare(&self, other: &Number) -> Ordering {
        let size = || {
            let powers = self.power.cmp(&other.power);
            powers.then_with(|| compare_digits(self.digits, other.digits))
        };
        self.sign.cmp(&other.sign).then_with(|| match self.sign {
            0 => Ordering::Equal,
            1 => size(),
            _ => size().reverse(),
        })
    }
}

/// The exponent that `text` starts with, such as `e-3`, or 0.
fn exponent(text: &[u8]) -> i64 {
    let Some((b'e' | b'E', rest)) = text.split_first() else { return 0 };
    let (is_negative, rest) = match rest.split_first() {
        Some((sign @ (b'-' | b'+'), rest)) => (*sign == b'-', rest),
        _ => (false, rest),
    };
    let digits = rest.iter().take_while(|byte| byte.is_ascii_digit());
    let size = digits
        .fold(0_i64, |size, digit| size.saturating_mul(10).saturating_add(i64::from(digit - b'0')));
    if is_negative { -size } else { size }
}

/// The order of two rows of digits that start at the same power of ten.
fn compare_digits(one: &[u8], other: &[u8]) -> Ordering {
    let [mut one, mut other] = [one, other].map(|digits| digits.iter().filter(|&&b| b != b'.'));
    loop {
        let pair = (one.next(), other.next());
        if pair == (None, None) {
            return Ordering::Equal;
        }
        let order = pair.0.unwrap_or(&b'0').cmp(pair.1.unwrap_or(&b'0'));
        if order.is_ne() {
            return order;
        }
    }
}
