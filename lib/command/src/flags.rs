//! The flags a command starts with, read as Plan 9's `ARGBEGIN` reads them.

use core::iter::Peekable;

/// The command line after the program's name: single-letter flags, alone or
/// grouped as in `-ac`, and then the operands.  `--` ends the flags, and so
/// does the first argument that does not start with `-` or is only that.
pub struct Flags<'a, I: Iterator<Item = &'a str>> {
    args: Peekable<I>,
    group: &'a str,
    ended: bool,
}

impl<'a, I: Iterator<Item = &'a str>> Flags<'a, I> {
    /// The flags and operands of `args`, which has no program name in it.
    pub fn new(args: I) -> Flags<'a, I> {
        Flags { args: args.peekable(), group: "", ended: false }
    }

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
    pub fn value(&mut self) -> Option<&'a str> {
        match core::mem::take(&mut self.group) {
            "" => self.args.next(),
            rest => Some(rest),
        }
    }

    /// The operands, once [`next_flag`](Flags::next_flag) has given `None`.
    pub fn operands(self) -> impl Iterator<Item = &'a str> {
        self.args
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;
    use alloc::vec::Vec;

    /// The flags and the operands of `args`, where `m` takes a value, which
    /// follows it in brackets.
    fn parse<'a>(args: &[&'a str]) -> (String, Vec<&'a str>) {
        let mut flags = Flags::new(args.iter().copied());
        let mut seen = String::new();
        while let Some(flag) = flags.next_flag() {
            seen.push(flag);
            if flag == 'm' {
                seen.extend(["[", flags.value().unwrap_or("none"), "]"]);
            }
        }
        assert_eq!(flags.next_flag(), None);
        (seen, flags.operands().collect())
    }

    #[test]
    fn flags_come_alone_or_grouped() {
        assert_eq!(parse(&["-a", "-bc", "x", "-d"]), ("abc".into(), ["x", "-d"].into()));
        assert_eq!(parse(&["-é"]), ("é".into(), [].into()));
        assert_eq!(parse(&[]), ("".into(), [].into()));
    }

    #[test]
    fn a_value_is_attached_or_next() {
        assert_eq!(parse(&["-m64", "x"]), ("m[64]".into(), ["x"].into()));
        assert_eq!(parse(&["-am", "64", "-b", "x"]), ("am[64]b".into(), ["x"].into()));
        assert_eq!(parse(&["-m", "-a"]), ("m[-a]".into(), [].into()));
        assert_eq!(parse(&["-m", "", "x"]), ("m[]".into(), ["x"].into()));
        assert_eq!(parse(&["-m"]), ("m[none]".into(), [].into()));
    }

    #[test]
    fn two_dashes_end_the_flags_and_one_is_an_operand() {
        assert_eq!(parse(&["-a", "--", "-b", "--"]), ("a".into(), ["-b", "--"].into()));
        assert_eq!(parse(&["-a", "-", "-b"]), ("a".into(), ["-", "-b"].into()));
        assert_eq!(parse(&["", "-b"]), ("".into(), ["", "-b"].into()));
        assert_eq!(parse(&["--a"]), ("-a".into(), [].into()));
    }
}
