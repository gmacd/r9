//! The lines of a file that says how a name space is made, such as `/lib/namespace`: a command a line,
//! as `bind`, `mount` and `unmount` take them, and `cd`, `clear` and `.`.

use alloc::string::String;
use alloc::vec::Vec;

/// Where a tree goes in a union, and whether files are made in it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct How {
    pub is_after: bool,
    pub is_before: bool,
    pub can_create: bool,
}

/// What a line asks for.
#[derive(PartialEq, Eq, Debug)]
pub enum Step {
    Bind {
        how: How,
        new: String,
        old: String,
    },
    Mount {
        how: How,
        server: String,
        old: String,
        spec: Option<String>,
    },
    Unmount {
        new: Option<String>,
        old: String,
    },
    Cd(String),
    /// Make the name space as empty as a new one.
    Clear,
    /// Do the lines of this file.
    Read(String),
}

/// What is between words, and at the end of a line that was made elsewhere.
const BLANKS: [char; 3] = [' ', '\t', '\r'];

const ERR_QUOTE: &str = "a quote has no end";
const ERR_COMMAND: &str = "unknown command";
const ERR_FLAG: &str = "unknown flag";
const ERR_WHERE: &str = "-a and -b together";
const ERR_WORDS: &str = "wrong number of arguments";

/// What `line` asks for, or `None` if it is empty or a comment.  `value` gives the first element of a
/// variable, or nothing.
pub fn parse(
    line: &str,
    value: impl Fn(&str) -> Option<String>,
) -> Result<Option<Step>, &'static str> {
    if line.trim_start_matches(BLANKS).starts_with('#') {
        return Ok(None);
    }
    let mut words = words(line, value)?.into_iter().peekable();
    let Some(command) = words.next() else { return Ok(None) };
    let mut how = How::default();
    if ["bind", "mount"].contains(&&command[..]) {
        while let Some(flags) = words.next_if(|word| word.len() > 1 && word.starts_with('-')) {
            if flags == "--" {
                break;
            }
            for flag in flags.chars().skip(1) {
                match flag {
                    'a' => how.is_after = true,
                    'b' => how.is_before = true,
                    'c' => how.can_create = true,
                    _ => return Err(ERR_FLAG),
                }
            }
        }
        if how.is_after && how.is_before {
            return Err(ERR_WHERE);
        }
    }
    let mut names = [const { None }; 3];
    for (at, word) in words.enumerate() {
        *names.get_mut(at).ok_or(ERR_WORDS)? = Some(word);
    }
    Ok(Some(match (&command[..], names) {
        ("bind", [Some(new), Some(old), None]) => Step::Bind { how, new, old },
        ("mount", [Some(server), Some(old), spec]) => Step::Mount { how, server, old, spec },
        ("unmount", [Some(old), None, None]) => Step::Unmount { new: None, old },
        ("unmount", [new, Some(old), None]) => Step::Unmount { new, old },
        ("cd", [Some(dir), None, None]) => Step::Cd(dir),
        ("clear", [None, ..]) => Step::Clear,
        (".", [Some(file), None, None]) => Step::Read(file),
        ("bind" | "mount" | "unmount" | "cd" | "clear" | ".", _) => return Err(ERR_WORDS),
        _ => return Err(ERR_COMMAND),
    }))
}

/// The words of `line`, with the values of variables, which are never split, and without quotes.
fn words(line: &str, value: impl Fn(&str) -> Option<String>) -> Result<Vec<String>, &'static str> {
    let mut words = Vec::new();
    let mut rest = line.trim_start_matches(BLANKS);
    while !rest.is_empty() {
        let mut word = String::new();
        while let Some(first) = rest.chars().next().filter(|c| !BLANKS.contains(c)) {
            rest = &rest[first.len_utf8()..];
            match first {
                '\'' => loop {
                    let (text, after) = rest.split_once('\'').ok_or(ERR_QUOTE)?;
                    word += text;
                    rest = after;
                    let Some(after) = rest.strip_prefix('\'') else { break };
                    word.push('\'');
                    rest = after;
                },
                '$' => {
                    let is_end = |c: char| BLANKS.contains(&c) || "/.!'$".contains(c);
                    let (name, after) = rest.split_at(rest.find(is_end).unwrap_or(rest.len()));
                    word += &value(name).unwrap_or_default();
                    rest = after;
                }
                _ => word.push(first),
            }
        }
        words.push(word);
        rest = rest.trim_start_matches(BLANKS);
    }
    Ok(words)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    fn step(line: &str) -> Result<Option<Step>, &'static str> {
        parse(line, |name| match name {
            "user" => Some("ann".into()),
            "odd" => Some("a b'$user".into()),
            _ => None,
        })
    }

    #[test]
    fn each_command_is_read() {
        let how = |is_after, is_before, can_create| How { is_after, is_before, can_create };
        let some = |text: &str| Some(text.to_string());
        let bind = |how, new: &str, old: &str| Step::Bind { how, new: new.into(), old: old.into() };
        let mount = |how, spec| Step::Mount {
            how,
            server: "/srv/disk".into(),
            old: "/n/disk".into(),
            spec,
        };
        for (line, wanted) in [
            ("bind /boot/bin /bin", bind(How::default(), "/boot/bin", "/bin")),
            (" \tbind  -a\t/rc/bin   /bin \r", bind(how(true, false, false), "/rc/bin", "/bin")),
            ("bind -bc a b", bind(how(false, true, true), "a", "b")),
            ("bind -a -- -b -c", bind(how(true, false, false), "-b", "-c")),
            ("bind -b -c a b", bind(how(false, true, true), "a", "b")),
            ("bind -c /usr/$user/tmp /tmp", bind(how(false, false, true), "/usr/ann/tmp", "/tmp")),
            ("mount -c /srv/disk /n/disk", mount(how(false, false, true), None)),
            ("mount /srv/disk /n/disk main", mount(How::default(), some("main"))),
            ("unmount /tmp", Step::Unmount { new: None, old: "/tmp".into() }),
            ("unmount a /tmp", Step::Unmount { new: some("a"), old: "/tmp".into() }),
            ("cd /usr/$user", Step::Cd("/usr/ann".into())),
            ("clear", Step::Clear),
            (". /lib/namespace.local", Step::Read("/lib/namespace.local".into())),
        ] {
            assert_eq!(step(line), Ok(Some(wanted)), "{line}");
        }
        for line in ["", " \t", "# bind a b", "  # it's a comment"] {
            assert_eq!(step(line), Ok(None), "{line}");
        }
    }

    /// The value of a variable is one word, whatever it has, with its blanks, quotes and `$`.
    #[test]
    fn variables_and_quotes_make_no_other_words() {
        for (word, wanted) in [
            ("$odd", "a b'$user"),
            ("$user.old", "ann.old"),
            ("$user$user/x", "annann/x"),
            ("$nothing", ""),
            ("x$", "x"),
            ("a\u{a0}b\u{b}", "a\u{a0}b\u{b}"),
            ("'a b'", "a b"),
            ("'it''s'c", "it'sc"),
            ("'$user'", "$user"),
            ("''", ""),
            ("a#b", "a#b"),
            ("zoë", "zoë"),
        ] {
            assert_eq!(
                step(&alloc::format!("cd {word}")),
                Ok(Some(Step::Cd(wanted.into()))),
                "{word}"
            );
        }
    }

    #[test]
    fn what_is_wrong_is_an_error() {
        for (line, error) in [
            ("bind a", ERR_WORDS),
            ("bind a b c", ERR_WORDS),
            ("bind a b c d", ERR_WORDS),
            ("mount a", ERR_WORDS),
            ("unmount", ERR_WORDS),
            ("cd", ERR_WORDS),
            ("clear all", ERR_WORDS),
            (".", ERR_WORDS),
            ("bind -ab a b", ERR_WHERE),
            ("bind -C a b", ERR_FLAG),
            ("cd 'a", ERR_QUOTE),
            ("cd 'a''", ERR_QUOTE),
            ("import a b", ERR_COMMAND),
            ("Bind a b", ERR_COMMAND),
        ] {
            assert_eq!(step(line), Err(error), "{line}");
        }
    }
}
