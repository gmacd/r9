//! The flags a command starts with, read as Plan 9's `ARGBEGIN` reads them.

use core::iter::Peekable;

/// The command line after the program's name: single-letter flags, alone or
/// grouped as in `-ac`, and then the operands.  `--` ends the flags, and so
/// does the first argument that does not start with `-` or is only that.
pub struct Flags<I: Iterator<Item = &'static str>> {
    args: Peekable<I>,
    group: &'static str,
    ended: bool,
}

/// The program's own [`Flags`].
pub fn flags() -> Flags<impl Iterator<Item = &'static str>> {
    Flags { args: crate::args().skip(1).peekable(), group: "", ended: false }
}

impl<I: Iterator<Item = &'static str>> Flags<I> {
    /// The next flag, or `None` when there are no more.
    pub fn next_flag(&mut self) -> Option<char> {
        if self.group.is_empty() && !self.ended {
            let group = self.args.peek().and_then(|arg| arg.strip_prefix('-')).unwrap_or("");
            self.ended = group.is_empty() || group == "-";
            if !group.is_empty() {
                self.args.next();
            }
            if !self.ended {
                self.group = group;
            }
        }
        let mut letters = self.group.chars();
        let flag = letters.next();
        self.group = letters.as_str();
        flag
    }

    /// The value of the flag [`next_flag`](Flags::next_flag) has just given: the
    /// rest of its group, as in `-m64`, or the next argument.
    pub fn value(&mut self) -> Option<&'static str> {
        match core::mem::take(&mut self.group) {
            "" => self.args.next(),
            rest => Some(rest),
        }
    }

    /// The operands, once [`next_flag`](Flags::next_flag) has given `None`.
    pub fn operands(self) -> impl Iterator<Item = &'static str> {
        self.args
    }
}
