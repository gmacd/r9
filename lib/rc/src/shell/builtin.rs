//! The commands that are part of the shell.

use alloc::{format, vec::Vec};

use super::{Run, Shell, Stop, command::path_in, flag_bit};
use crate::{Error, World, join, matches_any, print_assignment, print_function, value::number};

/// The built-ins, but for `~`, which mostly is a command of its own kind.
const BUILTINS: [&[u8]; 12] = [
    b".", b"builtin", b"cd", b"eval", b"exec", b"exit", b"flag", b"rfork", b"shift", b"wait",
    b"whatis", b"~",
];

/// The letters of `rfork` with no arguments.
const RFORK_LETTERS: &[u8] = b"ens";

/// Whether `name` is that of a built-in.
pub(super) fn is_builtin(name: &[u8]) -> bool {
    BUILTINS.contains(&name)
}

impl Shell<'_> {
    /// Run the built-in or else the program called `name`.  `is_kept` is set when the
    /// command's redirections and assignments are to stay.
    pub(super) fn builtin_or_program(
        &mut self,
        name: &[u8],
        arguments: &[Vec<u8>],
        is_last: bool,
        is_kept: &mut bool,
    ) -> Run {
        if !is_builtin(name) {
            return self.program(name, arguments, is_last);
        }
        let result = match name {
            b"." => return self.source(arguments),
            b"builtin" => {
                return match arguments.split_first() {
                    Some((name, rest)) => self.builtin_or_program(name, rest, is_last, is_kept),
                    None => {
                        self.set_status(b"");
                        Ok(())
                    }
                };
            }
            b"eval" => {
                self.set_status(b"");
                let text = self.require(name, join(arguments))?;
                return self.text(&text);
            }
            b"exec" => {
                let Some((name, rest)) = arguments.split_first() else {
                    *is_kept = true;
                    self.set_status(b"");
                    return Ok(());
                };
                return self.program_in_place(name, rest);
            }
            b"exit" => {
                if let Some(status) = arguments.first() {
                    self.set_status(status);
                }
                return Err(Stop::Exit);
            }
            b"wait" => return self.wait(arguments),
            b"cd" => self.cd(arguments),
            b"flag" => self.flag(arguments),
            b"rfork" => {
                let letters = arguments.first().map_or(RFORK_LETTERS, |letters| letters);
                self.machine.rfork(letters).map(|()| true)
            }
            b"shift" => self.shift(arguments),
            b"whatis" => self.whatis(arguments),
            _ => Ok(self.is_match(arguments)),
        };
        match result {
            Ok(true) => self.set_status(b""),
            Ok(false) if name == b"~" => self.set_status(b"no match"),
            Ok(false) if name == b"flag" => self.set_status(b"flag not set"),
            Ok(false) => {}
            Err(error) => self.fail(name, &error),
        }
        Ok(())
    }

    /// Become a program.  The shell goes on only if there is no such program.
    fn program_in_place(&mut self, name: &[u8], arguments: &[Vec<u8>]) -> Run {
        let path = self.find(name).unwrap_or_else(|| name.to_vec());
        if self.machine.is_program(&path) {
            let run = |shell: &mut Self| shell.become_program(name, &path, arguments);
            return self.labelled(Some(name), run);
        }
        let is_there = name.contains(&b'/') && self.machine.exists(&path).unwrap_or(false);
        let error = if is_there { "file is not executable" } else { "file does not exist" };
        self.fail(name, &Error::new(error));
        Ok(())
    }

    /// `. file ...`
    fn source(&mut self, arguments: &[Vec<u8>]) -> Run {
        let Some((name, rest)) = arguments.split_first() else {
            self.fail(b".", &Error::new("missing file name"));
            return Ok(());
        };
        let path = self.find_file(name);
        let text = self.read_file(&path);
        let Some(text) = self.check(&[b".: ", &path[..]].concat(), text) else { return Ok(()) };
        let old = self.variable(b"*").to_vec();
        self.set_private(b"*", rest.to_vec());
        let result = self.text(&text);
        self.set_private(b"*", old);
        result
    }

    /// The path of a file for `.`, which need not be executable.
    fn find_file(&mut self, name: &[u8]) -> Vec<u8> {
        if name.contains(&b'/') {
            return name.to_vec();
        }
        let directories = self.variable(b"path").to_vec();
        directories
            .iter()
            .map(|directory| path_in(directory, name))
            .find(|path| self.machine.exists(path).unwrap_or(false))
            .unwrap_or_else(|| name.to_vec())
    }

    /// `wait [pid]`.  The status is that of the command, or empty for all of them.
    fn wait(&mut self, arguments: &[Vec<u8>]) -> Run {
        let Some(argument) = arguments.first() else {
            while self.wait_for_any(true)? {}
            self.state.children.retain(|child| !child.is_background);
            self.set_status(b"");
            return Ok(());
        };
        let pid = number(argument).map(|pid| pid as u64);
        let mut children = self.state.children.iter();
        let child = children.find(|child| child.is_background && Some(child.pid) == pid);
        let Some(pid) = child.map(|child| child.pid) else {
            self.fail(b"wait", &Error::new("no such child"));
            return Ok(());
        };
        let status = self.wait_for(pid, true)?;
        self.set_status(&status);
        Ok(())
    }

    fn cd(&mut self, arguments: &[Vec<u8>]) -> Result<bool, Error> {
        let [directory] = arguments else {
            return match (arguments, self.variable(b"home")) {
                ([], [home, ..]) => {
                    let home = home.clone();
                    self.machine.change_directory(&home).map(|()| true)
                }
                ([], []) => Err(Error::new("no $home")),
                _ => Err(Error::new("too many arguments")),
            };
        };
        let is_rooted = [&b"/"[..], b"#", b"./", b"../"]
            .iter()
            .any(|start| directory.starts_with(start) || matches!(&directory[..], b"." | b".."));
        let places = if is_rooted { Vec::new() } else { self.variable(b"cdpath").to_vec() };
        for place in places {
            let path = path_in(&place, directory);
            if self.machine.change_directory(&path).is_ok() {
                if !matches!(&place[..], b"" | b".") {
                    self.machine.write(1, &[&path[..], b"\n"].concat())?;
                }
                return Ok(true);
            }
        }
        self.machine
            .change_directory(directory)
            .map(|()| true)
            .map_err(|error| Error::new(format!("{}: {error}", shown(directory))))
    }

    /// `flag f [+-]`, which with no sign asks whether the flag is set.
    fn flag(&mut self, arguments: &[Vec<u8>]) -> Result<bool, Error> {
        let (flag, sign) = match arguments {
            [flag] => (flag, None),
            [flag, sign] => (flag, Some(&sign[..])),
            _ => return Err(Error::new("needs a flag, and + or -")),
        };
        let &[letter] = &flag[..] else { return Err(Error::new("bad flag")) };
        if flag_bit(letter).is_none() {
            return Err(Error::new("bad flag"));
        }
        match sign {
            None => return Ok(self.has_flag(letter)),
            Some(b"+") => self.set_flag(letter, true),
            Some(b"-") => self.set_flag(letter, false),
            Some(_) => return Err(Error::new("needs a flag, and + or -")),
        }
        Ok(true)
    }

    fn shift(&mut self, arguments: &[Vec<u8>]) -> Result<bool, Error> {
        let count = match arguments.first() {
            None => 1,
            Some(count) => number(count).ok_or_else(|| Error::new("bad number"))?,
        };
        let rest = self.variable(b"*").iter().skip(count).cloned().collect();
        self.set_private(b"*", rest);
        Ok(true)
    }

    /// Print what names are.  The value is whether all of them are something.
    fn whatis(&mut self, names: &[Vec<u8>]) -> Result<bool, Error> {
        self.set_status(b"");
        let mut is_known = true;
        for name in names {
            let value = self.state.variables.get(name);
            let mut text = value.map_or(Vec::new(), |value| print_assignment(name, value));
            if let Some(body) = self.state.functions.get(name) {
                text.extend(print_function(name, body));
            } else if BUILTINS.contains(&&name[..]) {
                text.extend([b"builtin ", &name[..], b"\n"].concat());
            } else if !name.is_empty()
                && let Some(path) = self.find(name)
                && self.machine.is_program(&path)
            {
                text.extend([&path[..], b"\n"].concat());
            }
            if text.is_empty() {
                let what = [b"whatis: ", &name[..]].concat();
                self.fail(&what, &Error::new("file does not exist"));
                is_known = false;
            }
            self.machine.write(1, &text)?;
        }
        Ok(is_known)
    }

    /// `~` with patterns that are strings.
    fn is_match(&mut self, arguments: &[Vec<u8>]) -> bool {
        let Some((subject, patterns)) = arguments.split_first() else { return false };
        let patterns: Result<Vec<_>, _> =
            patterns.iter().map(|pattern| crate::Text::new(pattern, true)).collect();
        patterns.is_ok_and(|patterns| matches_any(core::slice::from_ref(subject), &patterns))
    }
}

/// Bytes as text to print.
fn shown(bytes: &[u8]) -> alloc::borrow::Cow<'_, str> {
    alloc::string::String::from_utf8_lossy(bytes)
}
