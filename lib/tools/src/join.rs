//! `join`: the lines of two files that have a field in common.

use alloc::vec::Vec;
use core::cmp::Ordering;

use command::Error;

use crate::{NextLine, append};

/// A field of the output.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Column {
    /// The field that both lines have.
    Common,
    /// A field of the first or second file, both counted from 0.
    Of(usize, usize),
}

/// What the command line asks for.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Options<'a> {
    /// The join field of each file, from 0.
    pub fields: [usize; 2],
    /// Whether the lines of each file that have no pair are printed.
    pub unpaired: [bool; 2],
    pub is_paired: bool,
    /// What an empty field is printed as.
    pub empty: &'a str,
    /// The character between fields, which else are separated by white space.
    pub separator: Option<&'a str>,
    /// The fields of the output, if they aren't all.
    pub columns: Vec<Column>,
}

impl<'a> Options<'a> {
    /// The options and the two files of the command line `args`, or `None` when it is wrong.
    pub fn parse(mut args: &[&'a str]) -> Option<(Options<'a>, [&'a str; 2])> {
        let mut options = Options {
            fields: [0; 2],
            unpaired: [false; 2],
            is_paired: true,
            empty: "",
            separator: None,
            columns: Vec::new(),
        };
        while let [arg, rest @ ..] = args
            && let Some(flag) = arg.strip_prefix('-').filter(|flag| !flag.is_empty())
        {
            args = rest;
            if flag == "-" {
                break;
            }
            let (letter, mut value) = flag.split_at_checked(1)?;
            let mut which = 0..2;
            if letter == "j" && matches!(value, "1" | "2") {
                which = if value == "1" { 0..1 } else { 1..2 };
                value = "";
            }
            if value.is_empty() {
                (value, args) = args.split_first().map(|(value, rest)| (*value, rest))?;
            }
            match letter {
                "a" => options.unpaired[file(value)?] = true,
                "v" => {
                    options.unpaired[file(value)?] = true;
                    options.is_paired = false;
                }
                "e" => options.empty = value,
                "1" => options.fields[0] = field(value)?,
                "2" => options.fields[1] = field(value)?,
                "j" => options.fields[which].fill(field(value)?),
                "t" if value.chars().count() == 1 => options.separator = Some(value),
                "o" => {
                    options.columns = value.split(',').map(column).collect::<Option<_>>()?;
                    while !value.contains(',')
                        && let [next, rest @ ..] = args
                        && let Some(column) = column(next)
                    {
                        options.columns.push(column);
                        args = rest;
                    }
                }
                _ => return None,
            }
        }
        let &[first, second] = args else { return None };
        Some((options, [first, second]))
    }

    /// The fields of `line`.
    fn split<'l>(&'l self, line: &'l [u8]) -> impl Iterator<Item = &'l [u8]> {
        let blanks = line.split(|byte| b" \t".contains(byte)).filter(|field| !field.is_empty());
        let mut left = Some(line);
        let separated = core::iter::from_fn(move || {
            let (line, separator) = (left?, self.separator?.as_bytes());
            let end = line.windows(separator.len()).position(|bytes| bytes == separator);
            left = end.map(|end| &line[end + separator.len()..]);
            Some(&line[..end.unwrap_or(line.len())])
        });
        blanks.filter(|_| self.separator.is_none()).chain(separated)
    }

    /// The join field of a `line` of a file.
    fn key<'l>(&'l self, file: usize, line: &'l [u8]) -> &'l [u8] {
        self.split(line).nth(self.fields[file]).unwrap_or(b"")
    }

    /// Give `write` the output for a pair of lines, or for one without a pair.
    fn print(&self, lines: [Option<&[u8]>; 2], write: &mut impl FnMut(&[u8])) {
        let mut is_first = true;
        let mut print = |field: &[u8]| {
            if !core::mem::take(&mut is_first) {
                write(self.separator.unwrap_or(" ").as_bytes());
            }
            write(if field.is_empty() { self.empty.as_bytes() } else { field });
        };
        let keys = [0, 1].map(|file| lines[file].map(|line| self.key(file, line)));
        let key = keys[0].or(keys[1]).unwrap_or(b"");
        for &column in &self.columns {
            print(match column {
                Column::Common => key,
                Column::Of(file, field) => {
                    lines[file].and_then(|line| self.split(line).nth(field)).unwrap_or(b"")
                }
            });
        }
        if self.columns.is_empty() {
            print(key);
            for (file, line) in lines.into_iter().enumerate() {
                let fields = self.split(line.unwrap_or(b"")).enumerate();
                let others = fields.filter(|&(n, _)| line.is_some() && n != self.fields[file]);
                others.for_each(|(_, field)| print(field));
            }
        }
        write(b"\n");
    }
}

/// The place of the file that `text` numbers from 1.
fn file(text: &str) -> Option<usize> {
    field(text).filter(|&file| file < 2)
}

/// The place of the field that `text` numbers from 1.
fn field(text: &str) -> Option<usize> {
    text.parse::<usize>().ok()?.checked_sub(1)
}

fn column(text: &str) -> Option<Column> {
    if text == "0" {
        return Some(Column::Common);
    }
    let (of, number) = text.split_once('.')?;
    Some(Column::Of(file(of)?, field(number)?))
}

/// Join the lines of two files, and give `write` the output in pieces.
pub fn join(
    [first, second]: [&mut NextLine; 2],
    options: &Options,
    mut write: impl FnMut(&[u8]),
) -> Result<(), Error> {
    let (mut a, mut b) = (Vec::new(), Vec::new());
    let mut ends = Vec::new();
    let mut group = Vec::new();
    let (mut has_a, mut has_b) = (first(&mut a), second(&mut b));
    while has_a && (has_b || options.unpaired[0]) || has_b && options.unpaired[1] {
        let order = match (has_a, has_b) {
            (true, false) => Ordering::Less,
            (false, _) => Ordering::Greater,
            _ => options.key(0, &a).cmp(options.key(1, &b)),
        };
        if order.is_ne() {
            let is_first = order.is_lt();
            if options.unpaired[usize::from(!is_first)] {
                let lines = if is_first { [Some(&a[..]), None] } else { [None, Some(&b[..])] };
                options.print(lines, &mut write);
            }
            if is_first {
                has_a = first(&mut a);
            } else {
                has_b = second(&mut b);
            }
            continue;
        }
        group.clear();
        ends.clear();
        while has_b && options.key(1, &b) == options.key(0, &a) {
            append(&mut group, &b)?;
            ends.try_reserve(1).map_err(|_| command::ERR_NOMEM)?;
            ends.push(group.len());
            has_b = second(&mut b);
        }
        let key_line = 0..ends[0];
        while has_a && options.key(0, &a) == options.key(1, &group[key_line.clone()]) {
            let mut start = 0;
            for &end in ends.iter().filter(|_| options.is_paired) {
                options.print([Some(&a), Some(&group[start..end])], &mut write);
                start = end;
            }
            has_a = first(&mut a);
        }
    }
    Ok(())
}
