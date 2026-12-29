//! Plan 9's `uniq`: which of adjacent lines are written.

use alloc::vec::Vec;
use command::{ERR_NOMEM, Error};

use crate::character::length_of;
use crate::order::skip_fields;
use crate::parse::is_place;

/// What the arguments of `uniq` ask for.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Options {
    /// `-u`: write the lines that are not repeated.
    pub unique: bool,
    /// `-d`: write one of the lines that are.  With both, or neither, all are written.
    pub repeated: bool,
    /// `-c`: write how often each came, and all.
    pub counts: bool,
    /// `-num`: the fields that are not compared, with the blanks before each.
    pub fields: usize,
    /// `+num`: the characters after those that are not compared.
    pub characters: usize,
}

impl Options {
    /// Take the arguments of `uniq`, which have no program name in them, and return the file
    /// too if there is one, or `None` when they are wrong.
    pub fn parse<'a>(args: impl Iterator<Item = &'a str>) -> Option<(Options, Option<&'a str>)> {
        let mut args = args.peekable();
        let mut options = Options::default();
        while let Some(arg) =
            args.next_if(|arg| arg.len() > 1 && arg.starts_with('-') || is_place(arg, '+'))
        {
            if arg == "--" {
                break;
            } else if is_place(arg, '-') {
                options.fields = arg[1..].parse().ok()?;
            } else if is_place(arg, '+') {
                options.characters = arg[1..].parse().ok()?;
            } else {
                for letter in arg[1..].chars() {
                    match letter {
                        'u' => options.unique = true,
                        'd' => options.repeated = true,
                        'c' => options.counts = true,
                        _ => return None,
                    }
                }
            }
        }
        let file = args.next();
        args.next().is_none().then_some((options, file))
    }

    /// The part of `line` that is compared.
    fn part<'a>(&self, line: &'a [u8]) -> &'a [u8] {
        let rest = &line[skip_fields(line, self.fields, None).1..];
        &rest[length_of(rest, self.characters)..]
    }
}

/// The run of equal lines that is being read.
pub struct Run {
    options: Options,
    /// The first line of the run.
    first: Vec<u8>,
    /// The lines of the run, 0 before there is any.
    count: usize,
}

impl Run {
    /// A run that no line is in yet.
    pub const fn new(options: Options) -> Run {
        Run { options, first: Vec::new(), count: 0 }
    }

    /// Take the next line.  If it ends the run, `out` is given the first line of that when it is
    /// to be written, after the count when that is asked for.
    pub fn line(
        &mut self,
        line: &[u8],
        out: impl FnMut(Option<usize>, &[u8]),
    ) -> Result<(), Error> {
        if self.count > 0 && self.options.part(&self.first) == self.options.part(line) {
            self.count += 1;
            return Ok(());
        }
        self.end(out);
        self.first.clear();
        self.first.try_reserve(line.len()).map_err(|_| ERR_NOMEM)?;
        self.first.extend_from_slice(line);
        self.count = 1;
        Ok(())
    }

    /// End the run, as [`line`](Run::line) does, at the end of the input.
    pub fn end(&mut self, mut out: impl FnMut(Option<usize>, &[u8])) {
        let Options { unique, repeated, counts, .. } = self.options;
        let is_written = counts || unique == repeated || repeated == (self.count > 1);
        if self.count > 0 && is_written {
            out(counts.then_some(self.count), &self.first);
        }
        self.count = 0;
    }
}
