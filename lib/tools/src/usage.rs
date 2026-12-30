//! `du`: how much is in files and directories.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use command::{Flags, OwnedStat};

/// The prefixes for each further factor of 1024.
const PREFIXES: [&str; 7] = ["", "k", "M", "G", "T", "P", "E"];

/// What is printed of a file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Value {
    Size,
    Changed,
    Read,
    Qid,
}

/// How a value is printed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Style {
    Whole,
    /// As C's `%g`.
    Fraction,
    /// As a number below 1024 with a prefix.
    Scaled,
}

/// What the command line asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Options {
    /// Whether each file has a line.
    pub is_all: bool,
    /// Whether only the operands have one.
    pub is_summary: bool,
    pub is_quiet: bool,
    value: Value,
    style: Style,
    /// What sizes are rounded up to.
    block: u64,
    /// What sizes are divided by.
    unit: u64,
}

impl Options {
    /// The options and the files of the command line `args`, or `None` when it is wrong.
    pub fn parse<'a, I: Iterator<Item = &'a str>>(args: I) -> Option<(Options, Vec<&'a str>)> {
        let mut flags = Flags::new(args);
        let mut options = Options {
            is_all: false,
            is_summary: false,
            is_quiet: false,
            value: Value::Size,
            style: Style::Whole,
            block: 1024,
            unit: 1024,
        };
        let (mut block, mut unit, mut is_bytes) = (None, None, false);
        while let Some(flag) = flags.next_flag() {
            match flag {
                'a' => options.is_all = true,
                's' => options.is_summary = true,
                'f' => options.is_quiet = true,
                'n' => (options.is_all, is_bytes) = (true, true),
                't' if options.value == Value::Read => {}
                't' => options.value = Value::Changed,
                'u' => options.value = Value::Read,
                'q' => options.value = Value::Qid,
                'e' if options.style == Style::Scaled => {}
                'e' => options.style = Style::Fraction,
                'h' => options.style = Style::Scaled,
                'b' => block = Some(size(flags.value()?)?),
                'p' => {
                    let prefix = flags.value()?;
                    let place = PREFIXES.iter().position(|p| p.eq_ignore_ascii_case(prefix))?;
                    unit = Some(1 << (10 * place));
                }
                _ => return None,
            }
        }
        let is_scaled = options.style == Style::Scaled;
        if is_bytes || is_scaled || options.value != Value::Size {
            options.unit = 1;
        }
        options.unit = unit.unwrap_or(options.unit);
        options.block = block.unwrap_or(if is_bytes { 1 } else { options.block });
        Some((options, flags.operands().collect()))
    }

    /// What a file counts for in its directory.
    pub fn size(&self, stat: &OwnedStat) -> u64 {
        stat.length.div_ceil(self.block).saturating_mul(self.block)
    }

    /// The line for the file or directory `name`, in which there is `size`.
    pub fn line<'a>(&self, stat: &OwnedStat, size: u64, name: &'a str) -> Line<'a> {
        let value = match self.value {
            Value::Size => size,
            Value::Changed => stat.mtime.into(),
            Value::Read => stat.atime.into(),
            Value::Qid => stat.qid.path,
        };
        Line { options: *self, value, name }
    }
}

/// The size that `text` is, in bytes, or with a `k` after it in units of 1024.
fn size(text: &str) -> Option<u64> {
    let digits = text.trim_end_matches('k');
    let is_number = digits.bytes().all(|byte| byte.is_ascii_digit());
    let number: u64 = digits.parse().ok().filter(|&number| is_number && number > 0)?;
    (digits.len()..text.len()).try_fold(number, |number, _| number.checked_mul(1024))
}

/// A line of the output, without its newline.
pub struct Line<'a> {
    options: Options,
    value: u64,
    name: &'a str,
}

impl fmt::Display for Line<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let Line { options: Options { value: kind, style, unit, .. }, value, name } = *self;
        let scaled = value as f64 / unit as f64;
        match style {
            Style::Whole if kind == Value::Qid => write!(f, "{:016x}", value.div_ceil(unit))?,
            Style::Whole => write!(f, "{}", value.div_ceil(unit))?,
            Style::Fraction => f.write_str(&general(scaled))?,
            Style::Scaled => {
                let (mut scaled, mut place) = (scaled, 0);
                while scaled >= 1024.0 && place + 1 < PREFIXES.len() {
                    scaled /= 1024.0;
                    place += 1;
                }
                write!(f, "{}{}", general(scaled), PREFIXES[place])?;
            }
        }
        write!(f, "\t{name}")
    }
}

/// `number` as C's `%g` prints it.
fn general(number: f64) -> String {
    let mut text = String::new();
    let mut write = |bytes: &[u8]| text.extend(bytes.iter().map(|&byte| char::from(byte)));
    cformat::format(&mut write, b"%g", &mut Double(number));
    text
}

/// The one argument of a format for a `double`.
struct Double(f64);

impl cformat::Args for Double {
    fn int(&mut self) -> i32 {
        0
    }

    fn long(&mut self) -> i64 {
        0
    }

    fn double(&mut self) -> f64 {
        self.0
    }

    fn pointer(&mut self) -> usize {
        0
    }

    fn string(&mut self, _limit: Option<usize>) -> &[u8] {
        b""
    }
}
