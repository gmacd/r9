//! Values, and numbers and strings made of each other.

use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use crate::scan::Comparison;
use crate::text::{characters, count, offset, push_rune, rune};

/// The bytes of a string, which are shared and don't change.
pub type Text = Rc<[u8]>;

/// The whole numbers below this are written without the work of a format.
const EXACT: f64 = 1e15;

#[derive(Clone, Debug)]
pub enum Value {
    /// That of a variable nobody has set: 0 and the empty string.
    Unset,
    Number(f64),
    Text(Text),
    /// A string from outside, which is a number too if it looks like one.
    Input(Text),
    /// An array, by its place among them.  Only the parameter of a function is one.
    Array(usize),
}

impl Value {
    pub fn truth(truth: bool) -> Value {
        Value::Number(if truth { 1.0 } else { 0.0 })
    }

    pub fn text(text: impl Into<Text>) -> Value {
        Value::Text(text.into())
    }

    /// The number this is, unless it is only a string.
    pub fn as_number(&self) -> Option<f64> {
        match self {
            Value::Unset | Value::Array(_) => Some(0.0),
            Value::Number(number) => Some(*number),
            Value::Text(_) => None,
            Value::Input(text) => look_like_number(text),
        }
    }

    /// The number this is or starts with.
    pub fn number(&self) -> f64 {
        match self {
            Value::Unset | Value::Array(_) => 0.0,
            Value::Number(number) => *number,
            Value::Text(text) | Value::Input(text) => cformat::number::double(text).0,
        }
    }

    /// The string this is.  A number that isn't whole is written as `format` says.
    pub fn string(&self, format: &Text) -> Result<Text, String> {
        Ok(match self {
            Value::Unset | Value::Array(_) => Text::default(),
            Value::Number(number) => number_text(*number, format)?.into(),
            Value::Text(text) | Value::Input(text) => text.clone(),
        })
    }

    pub fn is_true(&self) -> bool {
        match self {
            Value::Unset | Value::Array(_) => false,
            Value::Number(number) => *number != 0.0,
            Value::Text(text) => !text.is_empty(),
            Value::Input(text) => look_like_number(text).map_or(!text.is_empty(), |n| n != 0.0),
        }
    }
}

/// Whether `left` and `right` compare as `comparison` says.
pub fn compare(
    comparison: Comparison,
    left: &Value,
    right: &Value,
    format: &Text,
) -> Result<bool, String> {
    Ok(match (left.as_number(), right.as_number()) {
        (Some(left), Some(right)) => holds(comparison, &left, &right),
        _ => holds(comparison, &left.string(format)?, &right.string(format)?),
    })
}

fn holds<T: PartialOrd + ?Sized>(comparison: Comparison, left: &T, right: &T) -> bool {
    match comparison {
        Comparison::Less => left < right,
        Comparison::LessOrEqual => left <= right,
        Comparison::Equal => left == right,
        Comparison::NotEqual => left != right,
        Comparison::Greater => left > right,
        Comparison::GreaterOrEqual => left >= right,
    }
}

/// The number that `text` is, with blanks around it.
fn look_like_number(text: &[u8]) -> Option<f64> {
    let text = text.trim_ascii();
    let (number, len) = cformat::number::double(text);
    (len > 0 && len == text.len() && number.is_finite()).then_some(number)
}

/// `number` without its fraction.
pub fn whole(number: f64) -> f64 {
    if number.is_finite() { number - number % 1.0 } else { number }
}

fn number_text(number: f64, format: &Text) -> Result<Vec<u8>, String> {
    if number % 1.0 != 0.0 || !number.is_finite() {
        return print(format, &[Value::Number(number)], None);
    }
    Ok(if number.abs() < EXACT {
        format!("{}", number as i64).into_bytes()
    } else {
        let mut out = Vec::new();
        cformat::format(&mut |bytes| out.extend_from_slice(bytes), b"%.30g", &mut One(number));
        out
    })
}

/// The argument of one conversion.
struct One(f64);

impl cformat::Args for One {
    fn int(&mut self) -> i32 {
        self.0 as i32
    }

    fn long(&mut self) -> i64 {
        if self.0 < 0.0 { self.0 as i64 } else { self.0 as u64 as i64 }
    }

    fn double(&mut self) -> f64 {
        self.0
    }

    fn pointer(&mut self) -> usize {
        0
    }

    fn string(&mut self, _: Option<usize>) -> &[u8] {
        b""
    }
}

/// `values` as `format` says, where numbers that `%s` writes are as `numbers` says.  Without that,
/// as when it is a number that is written, there is no `%s`.
pub fn print(format: &[u8], values: &[Value], numbers: Option<&Text>) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(format.len());
    let mut values = values.iter();
    let mut rest = format;
    while let Some(at) = rest.iter().position(|&byte| byte == b'%') {
        out.extend_from_slice(&rest[..at]);
        rest = &rest[at..];
        if let [b'%', b'%', after @ ..] = rest {
            out.push(b'%');
            rest = after;
            continue;
        }
        let mut next = || values.next().ok_or("not enough arguments for the format");
        let (conversion, len) = Conversion::parse(rest, &mut next)?;
        let shown = String::from_utf8_lossy(&rest[..len]);
        match conversion.kind {
            b's' => {
                let numbers = numbers.ok_or_else(|| format!("{shown} can't write a number"))?;
                conversion.pad(&next()?.string(numbers)?, &mut out);
            }
            b'c' => {
                let value = next()?;
                let mut character = Vec::new();
                if let Some(number) = value.as_number() {
                    push_rune(&mut character, rune(number as u32));
                } else if let Value::Text(text) | Value::Input(text) = value {
                    character.extend(characters(text).next().into_iter().flatten());
                }
                Conversion { precision: None, ..conversion }.pad(&character, &mut out);
            }
            b'd' | b'i' => {
                let number = next()?.number();
                let number = if number.is_nan() { 0.0 } else { number };
                let number = number.min(i64::MAX as f64 - 1024.0);
                conversion.number("l", number, &mut out);
            }
            b'o' | b'x' | b'X' | b'u' => conversion.number("l", next()?.number(), &mut out),
            b'e' | b'E' | b'f' | b'g' | b'G' => conversion.number("", next()?.number(), &mut out),
            _ => return Err(format!("{shown} is no conversion")),
        }
        rest = &rest[len..];
    }
    out.extend_from_slice(rest);
    Ok(out)
}

/// What stands from a `%` to the letter that ends it.
struct Conversion {
    flags: Vec<u8>,
    width: usize,
    precision: Option<usize>,
    kind: u8,
}

impl Conversion {
    /// The one that `text` starts with, and its length.  `next` gives the value of a `*`.
    fn parse<'a>(
        text: &[u8],
        next: &mut dyn FnMut() -> Result<&'a Value, &'static str>,
    ) -> Result<(Conversion, usize), String> {
        let mut at = 1;
        let flags = text[at..].iter().take_while(|byte| b"-+ #0".contains(byte));
        let mut flags: Vec<u8> = flags.copied().collect();
        at += flags.len();
        let width = size(text, &mut at, next)?;
        if width.is_some_and(|width| width < 0) {
            flags.push(b'-');
        }
        let mut precision = None;
        if text.get(at) == Some(&b'.') {
            at += 1;
            precision = usize::try_from(size(text, &mut at, next)?.unwrap_or(0)).ok();
        }
        at += text[at..].iter().take_while(|byte| b"hlL".contains(byte)).count();
        let kind = *text.get(at).ok_or("a conversion without its letter")?;
        let width = width.unwrap_or(0).unsigned_abs() as usize;
        Ok((Conversion { flags, width, precision, kind }, at + 1))
    }

    /// Add `text`, cut to the precision and with blanks up to the width, to `out`.
    fn pad(&self, text: &[u8], out: &mut Vec<u8>) {
        let text = &text[..self.precision.map_or(text.len(), |most| offset(text, most))];
        let blanks = self.width.saturating_sub(count(text));
        let is_left = self.flags.contains(&b'-');
        if !is_left {
            out.resize(out.len() + blanks, b' ');
        }
        out.extend_from_slice(text);
        if is_left {
            out.resize(out.len() + blanks, b' ');
        }
    }

    fn number(&self, size: &str, number: f64, out: &mut Vec<u8>) {
        let mut format = Vec::from(b"%");
        format.extend_from_slice(&self.flags);
        if self.width > 0 {
            format.extend_from_slice(format!("{}", self.width).as_bytes());
        }
        if let Some(precision) = self.precision {
            format.extend_from_slice(format!(".{precision}").as_bytes());
        }
        format.extend_from_slice(size.as_bytes());
        format.push(self.kind);
        cformat::format(&mut |bytes| out.extend_from_slice(bytes), &format, &mut One(number));
    }
}

/// The width or precision at `at` in `text`, and go on behind it.
fn size<'a>(
    text: &[u8],
    at: &mut usize,
    next: &mut dyn FnMut() -> Result<&'a Value, &'static str>,
) -> Result<Option<i32>, String> {
    if text.get(*at) == Some(&b'*') {
        *at += 1;
        return within(next()?.number()).map(Some);
    }
    let digits = text[*at..].iter().take_while(|byte| byte.is_ascii_digit());
    let len = digits.clone().count();
    let size = digits.fold(0.0, |size, digit| size * 10.0 + f64::from(digit - b'0'));
    *at += len;
    if len == 0 { Ok(None) } else { within(size).map(Some) }
}

/// The most characters that a conversion may be asked to make.
const SIZE_MAX: f64 = 1_000_000.0;

fn within(size: f64) -> Result<i32, String> {
    if size.abs() <= SIZE_MAX { Ok(size as i32) } else { Err("too wide a conversion".into()) }
}
