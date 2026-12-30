//! The expressions of `test`.
//!
//! An operand has the meaning its place gives it, so an argument that another and `=` or
//! `!=` come after is text to compare, whatever it says.  Any other that is an operator is
//! one, and lacks its operand when it is the last.

use alloc::string::String;

use crate::{OwnedStat, time};

/// What an expression asks of the machine.
pub trait Files {
    /// The stat of the file at `path`, or `None` when it can't be had.
    fn stat(&mut self, path: &str) -> Option<OwnedStat>;

    /// The user of the process.
    fn user(&mut self) -> String;

    /// Whether the descriptor `fd` is the console.
    fn is_console(&mut self, fd: u64) -> bool;

    /// The seconds since the start of 1970.
    fn now(&mut self) -> i64;
}

/// The argument that makes an expression wrong, and why.
pub type Wrong<'a> = (&'a str, &'static str);

const NO_OPERAND: &str = "missing operand";
const NO_CLOSE: &str = "missing )";
const NO_OPEN: &str = "missing (";
const NO_NUMBER: &str = "not a number";
const NO_COMPARISON: &str = "missing comparison of numbers";
const NO_TIME: &str = "bad time";
const NO_DESCRIPTOR: &str = "not a descriptor";

/// Whether the expression `args` is true.  With no argument it is not.  All of it is read,
/// but files are asked for only where the answer depends on them.  Arguments left over after
/// it are no error, unless the first closes a parenthesis that nothing opened.
pub fn is_true<'a>(args: &[&'a str], files: &mut dyn Files) -> Result<bool, Wrong<'a>> {
    if args.is_empty() {
        return Ok(false);
    }
    let mut expression = Expression { args, files };
    let value = expression.any(true, "test")?;
    if expression.args.first() == Some(&")") { Err((")", NO_OPEN)) } else { Ok(value) }
}

/// What is left to read of an expression.  Each method reads a part of it, and what it
/// returns counts only when the part `matters`.
struct Expression<'e, 'a> {
    args: &'e [&'a str],
    files: &'e mut dyn Files,
}

impl<'a> Expression<'_, 'a> {
    /// The next argument, if it is `want`.
    fn take(&mut self, want: &str) -> bool {
        let is_next = self.args.first() == Some(&want);
        self.args = &self.args[usize::from(is_next)..];
        is_next
    }

    /// The operand of `operator`.
    fn operand(&mut self, operator: &'a str) -> Result<&'a str, Wrong<'a>> {
        let (operand, rest) = self.args.split_first().ok_or((operator, NO_OPERAND))?;
        self.args = rest;
        Ok(operand)
    }

    /// Expressions with `-o` between them, the first the operand of `operator`.
    fn any(&mut self, matters: bool, operator: &'a str) -> Result<bool, Wrong<'a>> {
        let mut value = self.all(matters, operator)?;
        while self.take("-o") {
            value |= self.all(matters && !value, "-o")?;
        }
        Ok(value)
    }

    /// Expressions with `-a` between them, the first the operand of `operator`.
    fn all(&mut self, matters: bool, operator: &'a str) -> Result<bool, Wrong<'a>> {
        let mut value = self.one(matters, operator)?;
        while self.take("-a") {
            value &= self.one(matters && value, "-a")?;
        }
        Ok(value)
    }

    /// An expression with neither `-a` nor `-o` outside parentheses, the operand of
    /// `operator`.
    fn one(&mut self, matters: bool, operator: &'a str) -> Result<bool, Wrong<'a>> {
        let first = self.operand(operator)?;
        if let ["=" | "!=", second, rest @ ..] = self.args {
            let is_equal = self.args[0] == "=";
            self.args = rest;
            return Ok((first == *second) == is_equal);
        }
        match first {
            "!" => Ok(!self.one(matters, "!")?),
            "(" => {
                let value = self.any(matters, "(")?;
                if self.take(")") { Ok(value) } else { Err(("(", NO_CLOSE)) }
            }
            ")" if operator == "test" => Err((")", NO_OPEN)),
            ")" => Err((operator, NO_OPERAND)),
            "-a" | "-o" => Err((first, NO_OPERAND)),
            "-n" => Ok(!self.operand(first)?.is_empty()),
            "-z" => Ok(self.operand(first)?.is_empty()),
            "-t" => self.console(matters),
            "-l" => {
                let length = self.length()?;
                self.compare(Ok(length))?.ok_or(("-l", NO_COMPARISON))
            }
            "-b" | "-u" | "-g" => self.operand(first).map(|_| false),
            "-e" | "-f" | "-d" | "-r" | "-w" | "-x" | "-s" | "-A" | "-L" | "-T" => {
                let path = self.operand(first)?;
                let stat = if matters { self.files.stat(path) } else { None };
                Ok(stat.is_some_and(|stat| has(&stat, first, || self.files.user())))
            }
            _ => self.pair(first, matters),
        }
    }

    /// `first`, which is no operator, with the operator after it, or alone.
    fn pair(&mut self, first: &'a str, matters: bool) -> Result<bool, Wrong<'a>> {
        if let Some(value) = self.compare(number(first))? {
            return Ok(value);
        }
        let Some(&operator @ ("=" | "!=" | "-nt" | "-ot" | "-older")) = self.args.first() else {
            return Ok(!first.is_empty());
        };
        self.args = &self.args[1..];
        let second = self.operand(operator)?;
        if operator == "-older" {
            let now = if matters { self.files.now() } else { 0 };
            let moment = time::moment(second, now).ok_or((second, NO_TIME))?;
            return Ok(matters && self.time(first).is_some_and(|time| i64::from(time) < moment));
        }
        if !matters {
            return Ok(false);
        }
        let times = self.time(first).zip(self.time(second));
        Ok(times.is_some_and(|(a, b)| if operator == "-nt" { a > b } else { a < b }))
    }

    fn time(&mut self, path: &str) -> Option<u32> {
        self.files.stat(path).map(|stat| stat.mtime)
    }

    /// Compare `left` with the number after the next argument, when that is a way to compare
    /// them.  Only then is it wrong that `left` is no number.
    fn compare(&mut self, left: Result<i64, Wrong<'a>>) -> Result<Option<bool>, Wrong<'a>> {
        let Some(&operator @ ("-eq" | "-ne" | "-gt" | "-ge" | "-lt" | "-le")) = self.args.first()
        else {
            return Ok(None);
        };
        self.args = &self.args[1..];
        let left = left?;
        let right = match self.operand(operator)? {
            "-l" => self.length()?,
            text => number(text)?,
        };
        let order = left.cmp(&right);
        Ok(Some(match operator {
            "-eq" => order.is_eq(),
            "-ne" => order.is_ne(),
            "-gt" => order.is_gt(),
            "-ge" => order.is_ge(),
            "-lt" => order.is_lt(),
            _ => order.is_le(),
        }))
    }

    /// The characters in the operand of `-l`.
    fn length(&mut self) -> Result<i64, Wrong<'a>> {
        Ok(self.operand("-l")?.chars().count() as i64)
    }

    /// `-t`, whose operand may be left out.
    fn console(&mut self, matters: bool) -> Result<bool, Wrong<'a>> {
        let fd = match self.args.first() {
            None | Some(&("-a" | "-o" | ")")) => 1,
            Some(_) => {
                let text = self.operand("-t")?;
                text.parse().map_err(|_| (text, NO_DESCRIPTOR))?
            }
        };
        Ok(matters && self.files.is_console(fd))
    }
}

fn number(text: &str) -> Result<i64, Wrong<'_>> {
    text.parse().map_err(|_| (text, NO_NUMBER))
}

/// Whether the file with this `stat` is what `operator` asks for.  What it lets the `user` do is what
/// it lets everybody do, its owner if that is the user, and its group if that has the user's name:
/// who else is in a group only the server knows.
fn has(stat: &OwnedStat, operator: &str, user: impl FnOnce() -> String) -> bool {
    let bits = match operator {
        "-f" => return !stat.is_dir(),
        "-d" => return stat.is_dir(),
        "-s" => return stat.length > 0,
        "-r" => 0o4,
        "-w" => 0o2,
        "-x" => 0o1,
        "-A" => ninep::DMAPPEND,
        "-L" => ninep::DMEXCL,
        "-T" => ninep::DMTMP,
        _ => return true,
    };
    if bits > 0o7 {
        return stat.mode & bits != 0;
    }
    let user = user();
    let owners = if stat.uid == user { bits << 6 } else { 0 };
    let groups = if stat.gid == user { bits << 3 } else { 0 };
    stat.mode & (owners | groups | bits) != 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;
    use alloc::vec::Vec;
    use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP, QTDIR, Qid, Stat};

    /// A machine whose console is descriptor 1, and whose clock says 1000000.
    #[derive(Default)]
    struct Fake {
        asked: Vec<String>,
    }

    const NOW: i64 = 1_000_000;

    impl Files for Fake {
        fn stat(&mut self, path: &str) -> Option<OwnedStat> {
            self.asked.push(path.into());
            let (mode, length, mtime) = match path {
                "dir" => (DMDIR | 0o755, 0, 5),
                "old" => (0o644, 3, 10),
                "new" => (0o666, 0, 20),
                "tool" => (0o711, 1, 20),
                "log" => (DMAPPEND | 0o600, 0, 999_000),
                "lock" => (DMEXCL | 0o600, 0, 0),
                "temp" => (DMTMP | 0o600, 0, 0),
                "-a" | "=" => (0o644, 0, 0),
                "anns" => (0o600, 0, 0),
                "groups" => (0o060, 0, 0),
                "bobs" => (0o770, 0, 0),
                _ => return None,
            };
            let (uid, gid) = match path {
                "anns" => ("ann", "bob"),
                "groups" => ("bob", "ann"),
                _ => ("bob", "bob"),
            };
            let qid = Qid { ty: if mode & DMDIR != 0 { QTDIR } else { 0 }, ..Qid::default() };
            Some(OwnedStat::from(&Stat { qid, mode, length, mtime, uid, gid, ..Stat::unchanged() }))
        }

        fn user(&mut self) -> String {
            "ann".into()
        }

        fn is_console(&mut self, fd: u64) -> bool {
            fd == 1
        }

        fn now(&mut self) -> i64 {
            NOW
        }
    }

    /// What the words of `text` come to, where `''` is an empty one.
    fn result(text: &str) -> Result<bool, Wrong<'_>> {
        let args: Vec<&str> =
            text.split(' ').map(|word| if word == "''" { "" } else { word }).collect();
        is_true(&args, &mut Fake::default())
    }

    #[track_caller]
    fn expect(rows: &[(&str, bool)]) {
        for (text, want) in rows {
            assert_eq!(result(text), Ok(*want), "{text}");
        }
    }

    #[test]
    fn what_may_be_done_goes_by_the_user() {
        for (path, may) in
            [("anns", [true, true, false]), ("groups", [true, true, false]), ("bobs", [false; 3])]
        {
            for (operator, may) in ["-r", "-w", "-x"].into_iter().zip(may) {
                assert_eq!(result(&format!("{operator} {path}")), Ok(may), "{operator} {path}");
            }
        }
    }

    #[test]
    fn files_are_told_apart() {
        expect(&[
            ("-e old", true),
            ("-e dir", true),
            ("-e none", false),
            ("-f old", true),
            ("-f dir", false),
            ("-f none", false),
            ("-d dir", true),
            ("-d old", false),
            ("-d none", false),
            ("-r old", true),
            ("-r tool", false),
            ("-r none", false),
            ("-w new", true),
            ("-w old", false),
            ("-x tool", true),
            ("-x dir", true),
            ("-x old", false),
            ("-s old", true),
            ("-s new", false),
            ("-s none", false),
            ("-A log", true),
            ("-A old", false),
            ("-L lock", true),
            ("-L old", false),
            ("-T temp", true),
            ("-T old", false),
            ("-b old", false),
            ("-u old", false),
            ("-g old", false),
            ("-e -a", true),
        ]);
    }

    #[test]
    fn a_descriptor_is_the_console_or_not() {
        expect(&[
            ("-t", true),
            ("-t 1", true),
            ("-t 0", false),
            ("-t -a -e old", true),
            ("-t -o -e none", true),
            ("( -t )", true),
        ]);
    }

    #[test]
    fn files_are_compared_by_time() {
        expect(&[
            ("new -nt old", true),
            ("old -nt new", false),
            ("new -nt tool", false),
            ("old -ot new", true),
            ("new -ot old", false),
            ("new -ot tool", false),
            ("new -nt none", false),
            ("none -ot new", false),
            ("old -older 11", true),
            ("old -older 10", false),
            ("none -older 11", false),
            ("log -older 16m", true),
            ("log -older 17m", false),
            ("log -older 16m40s", false),
            ("log -older 16m39s", true),
            ("old -older 100y", false),
        ]);
    }

    #[test]
    fn strings_are_compared() {
        expect(&[
            ("a = a", true),
            ("a = b", false),
            ("a != a", false),
            ("a != b", true),
            ("'' = ''", true),
            ("-n a", true),
            ("-n ''", false),
            ("-z a", false),
            ("-z ''", true),
            ("a", true),
            ("''", false),
            ("-5", true),
            ("-foo", true),
            ("-e = -e", true),
            ("-e != -e", false),
            ("( = (", true),
            (") = (", false),
            ("! = !", true),
            ("-a = x", false),
            ("-e =", true),
        ]);
    }

    #[test]
    fn numbers_are_compared() {
        for (operator, below, equal, above) in [
            ("-eq", false, true, false),
            ("-ne", true, false, true),
            ("-gt", false, false, true),
            ("-ge", false, true, true),
            ("-lt", true, false, false),
            ("-le", true, true, false),
        ] {
            for (left, want) in [("-3", below), ("9", below), ("10", equal), ("100", above)] {
                assert_eq!(is_true(&[left, operator, "10"], &mut Fake::default()), Ok(want));
            }
        }
        expect(&[
            ("010 -eq 10", true),
            ("-l abc -eq 3", true),
            ("3 -eq -l abc", true),
            ("-l abc -gt -l ab", true),
            ("-l '' -eq 0", true),
            ("-l éé -eq 2", true),
        ]);
    }

    #[test]
    fn not_binds_before_and_and_that_before_or() {
        for (text, want) in [
            ("a -o a -a ''", true),
            ("'' -a a -o a", true),
            ("( a -o a ) -a ''", false),
            ("'' -a ( a -o a )", false),
            ("! '' -a ''", false),
            ("! ( '' -a '' )", true),
            ("! a -o a", true),
            ("! ( a -o a )", false),
            ("! ! a", true),
            ("( ( a ) )", true),
            ("a -a a -a a", true),
            ("'' -o '' -o a", true),
            ("a -a '' -o '' -a a", false),
        ] {
            assert_eq!(result(text), Ok(want), "{text}");
        }
    }

    #[test]
    fn nothing_is_false_and_what_is_left_over_is_let_be() {
        assert_eq!(is_true(&[], &mut Fake::default()), Ok(false));
        expect(&[("a b", true), ("'' b", false), ("a = b c", false), ("( a ) (", true)]);
    }

    #[test]
    fn a_wrong_expression_says_where() {
        for (text, wrong) in [
            ("-f", ("-f", NO_OPERAND)),
            ("-n", ("-n", NO_OPERAND)),
            ("-b", ("-b", NO_OPERAND)),
            ("!", ("!", NO_OPERAND)),
            ("-a", ("-a", NO_OPERAND)),
            ("-a b", ("-a", NO_OPERAND)),
            ("a -a", ("-a", NO_OPERAND)),
            ("a -o", ("-o", NO_OPERAND)),
            ("a -o -a b", ("-a", NO_OPERAND)),
            ("a =", ("=", NO_OPERAND)),
            ("a -nt", ("-nt", NO_OPERAND)),
            ("a -older", ("-older", NO_OPERAND)),
            ("1 -eq", ("-eq", NO_OPERAND)),
            ("1 -eq -l", ("-l", NO_OPERAND)),
            ("-l", ("-l", NO_OPERAND)),
            ("-l a", ("-l", NO_COMPARISON)),
            ("-l a = 1", ("-l", NO_COMPARISON)),
            ("(", ("(", NO_OPERAND)),
            ("( a", ("(", NO_CLOSE)),
            ("( a b )", ("(", NO_CLOSE)),
            ("( ( a )", ("(", NO_CLOSE)),
            (")", (")", NO_OPEN)),
            ("a )", (")", NO_OPEN)),
            ("( a ) )", (")", NO_OPEN)),
            ("( )", ("(", NO_OPERAND)),
            ("( a -o )", ("-o", NO_OPERAND)),
            ("x -eq 1", ("x", NO_NUMBER)),
            ("1 -eq x", ("x", NO_NUMBER)),
            ("'' -eq 1", ("", NO_NUMBER)),
            ("9223372036854775808 -gt 1", ("9223372036854775808", NO_NUMBER)),
            ("-t x", ("x", NO_DESCRIPTOR)),
            ("-t -1", ("-1", NO_DESCRIPTOR)),
            ("old -older 3x", ("3x", NO_TIME)),
            ("a -o ( b", ("(", NO_CLOSE)),
            ("'' -a 1 -eq x", ("x", NO_NUMBER)),
        ] {
            assert_eq!(result(text), Err(wrong), "{text}");
        }
    }

    #[test]
    fn only_the_files_that_matter_are_asked_for() {
        for (args, asked) in [
            (&["a", "-o", "-e", "x"][..], &[][..]),
            (&["", "-a", "-e", "x"], &[]),
            (&["a", "-o", "!", "(", "-e", "x", "-o", "y", "-nt", "z", ")"], &[]),
            (&["", "-a", "x", "-older", "3d", "-o", "-e", "y"], &["y"]),
            (&["-e", "x", "-a", "-e", "y"], &["x"]),
            (&["-e", "old", "-a", "-e", "y"], &["old", "y"]),
        ] {
            let mut files = Fake::default();
            assert!(is_true(args, &mut files).is_ok());
            assert_eq!(files.asked, asked, "{args:?}");
        }
    }
}
