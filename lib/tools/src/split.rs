//! `split`: a file in pieces.

use alloc::string::String;
use alloc::vec::Vec;

use command::Flags;
use regexp::Regexp;

/// The lines in a piece when nothing else is asked for.
const LINES: u64 = 1000;

/// How many names there are, from `aa` to `zz`.
const NAMES: u16 = 26 * 26;

/// What is wrong with the command line.
#[derive(Debug, PartialEq, Eq)]
pub enum Fault<'a> {
    Usage,
    /// An expression, and what is wrong with it.
    Expression(&'a str, regexp::Error),
}

/// Where the pieces start.
pub enum Cut {
    /// After so many lines.
    Lines(u64),
    /// At the lines that match one of these.
    At(Vec<Regexp>),
}

/// What the command line asks for.
pub struct Options<'a> {
    pub cut: Cut,
    stem: &'a str,
    suffix: &'a str,
    /// Whether the line that matches is left out.
    pub is_excluding: bool,
    is_folding: bool,
}

/// How the next piece is called.
#[derive(Debug, PartialEq, Eq)]
pub enum Name {
    /// The next name in their order, by [`Options::name`].
    Next,
    /// This one, which was in the line.
    Is(Vec<u8>),
}

impl<'a> Options<'a> {
    /// The options and the file of the command line `args`.
    pub fn parse(
        args: impl Iterator<Item = &'a str>,
    ) -> Result<(Options<'a>, Option<&'a str>), Fault<'a>> {
        let mut flags = Flags::new(args);
        let mut lines = LINES;
        let (mut stem, mut suffix) = ("x", "");
        let (mut is_excluding, mut is_folding) = (false, false);
        let mut patterns = Vec::new();
        while let Some(flag) = flags.next_flag() {
            match flag {
                'x' => is_excluding = true,
                'i' => is_folding = true,
                'n' | 'l' | 'e' | 'f' | 's' => {
                    let value = flags.value().ok_or(Fault::Usage)?;
                    match flag {
                        'e' => patterns.push(value),
                        'f' => stem = value,
                        's' => suffix = value,
                        _ => lines = value.parse().ok().filter(|&n| n > 0).ok_or(Fault::Usage)?,
                    }
                }
                _ => return Err(Fault::Usage),
            }
        }
        let mut operands = flags.operands();
        let file = operands.next();
        if operands.next().is_some() {
            return Err(Fault::Usage);
        }
        let as_asked = regexp::Options { fold_case: is_folding, ..Default::default() };
        let compile = |pattern: &'a str| {
            let compiled = Regexp::with_options(pattern, as_asked);
            compiled.map_err(|error| Fault::Expression(pattern, error))
        };
        let cut = if patterns.is_empty() {
            Cut::Lines(lines)
        } else {
            Cut::At(patterns.into_iter().map(compile).collect::<Result<_, _>>()?)
        };
        Ok((Options { cut, stem, suffix, is_excluding, is_folding }, file))
    }

    /// The name of the piece that `line` starts, or `None` when it starts none.
    pub fn starts(&self, line: &[u8]) -> Option<Name> {
        let Cut::At(expressions) = &self.cut else { return None };
        let found = expressions.iter().find_map(|expression| expression.find(line))?;
        let Some(range) = found.group(1) else { return Some(Name::Next) };
        let mut name = line[range].to_vec();
        if self.is_folding {
            name.make_ascii_lowercase();
        }
        name.extend_from_slice(self.suffix.as_bytes());
        Some(Name::Is(name))
    }

    /// The name with the number `n`, counted from 0, or `None` after the last.
    pub fn name(&self, n: u16) -> Option<String> {
        if n >= NAMES {
            return None;
        }
        let mut name = String::from(self.stem);
        if self.is_folding {
            name.make_ascii_lowercase();
        }
        let letters = [n / 26, n % 26].map(|letter| char::from(b'a' + letter as u8));
        name.extend(letters);
        Some(name)
    }
}
