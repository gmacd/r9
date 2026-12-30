//! Starting a shell, and reading its commands.

use alloc::{format, vec::Vec};

use super::{Machine, OWN, PRIVATE, Run, Shell, State, Stop};
use crate::{Command, Error, Mode, Parsed, World, decode, parse};

/// The bytes that one read of standard input asks for.
const PIECE: usize = 8 * 1024;

/// What a newline in a command is in the history, where each line is a command.
const LINE_END: u8 = 1;

/// The profile of a user who has none.
const PROFILE: &[u8] = b"/rc/lib/profile";

/// What the arguments ask for.
#[derive(Default)]
struct Options {
    command: Option<Vec<u8>>,
    is_login: bool,
    /// What `-i` and `-I` say, if either is there.
    is_interactive: Option<bool>,
    /// What `-c` doesn't take: a file and its arguments.
    operands: Vec<Vec<u8>>,
}

/// Run a shell that was started as `name` with `arguments`, and return the status that
/// the process ends with.
pub fn run(machine: &mut dyn Machine, name: &[u8], arguments: &[Vec<u8>]) -> Vec<u8> {
    let mut state = State::default();
    let mut shell = Shell { machine, state: &mut state };
    let Some(options) = shell.options(name, arguments) else {
        let _ = shell
            .machine
            .write(2, b"usage: rc [-srdiIlxepvV] [-c command] [-m initial] [file [arg ...]]\n");
        return b"usage".to_vec();
    };
    shell.set_up(&options);
    let result = shell.input(&options);
    if result != Err(Stop::Replaced)
        && !shell.state.is_child
        && let Some(body) = shell.state.functions.get(&b"sigexit"[..]).cloned()
    {
        let status = shell.status();
        if shell.call(&body, Vec::from([b"sigexit".to_vec()])) != Err(Stop::Exit) {
            shell.set_status(&status);
        }
    }
    shell.last_status()
}

impl Shell<'_> {
    /// Read the arguments, or `None` if they are wrong.
    fn options(&mut self, name: &[u8], arguments: &[Vec<u8>]) -> Option<Options> {
        let mut options = Options { is_login: name.starts_with(b"-"), ..Options::default() };
        let mut arguments = arguments.iter();
        while let Some([b'-', letters @ ..]) = arguments.as_slice().first().map(|first| &first[..])
        {
            if letters.is_empty() {
                break;
            }
            arguments.next();
            if letters == b"-" {
                break;
            }
            for (index, &letter) in letters.iter().enumerate() {
                match letter {
                    b'c' | b'm' => {
                        let rest = &letters[index + 1..];
                        let is_here = !rest.is_empty();
                        let value = if is_here { rest.to_vec() } else { arguments.next()?.clone() };
                        if letter == b'c' {
                            options.command = Some(value);
                        }
                        self.set_flag(letter, true);
                        break;
                    }
                    b'i' => options.is_interactive = Some(true),
                    b'I' => options.is_interactive = Some(false),
                    b'l' => options.is_login = true,
                    b'd' | b'e' | b'p' | b'r' | b's' | b'v' | b'V' | b'x' => {}
                    _ => return None,
                }
                self.set_flag(letter, true);
            }
        }
        options.operands = arguments.cloned().collect();
        Some(options)
    }

    /// Set the variables a shell starts with, and read the environment.
    fn set_up(&mut self, options: &Options) {
        let lists: [(&[u8], &[&[u8]]); 4] = [
            (b"ifs", &[b" \t\n"]),
            (b"path", &[b".", b"/bin"]),
            (b"prompt", &[b"% ", b" "]),
            (b"status", &[b""]),
        ];
        for (name, value) in lists {
            self.set_private(name, value.iter().map(|value| value.to_vec()).collect());
        }
        let pid = format!("{}", self.machine.pid()).into_bytes();
        self.set_private(b"pid", Vec::from([pid]));
        let entries = self.machine.environment();
        for (name, value) in self.check(b"environment", entries).unwrap_or_default() {
            self.import(&name, &value);
        }
        self.set_status(b"");
        let is_file = options.command.is_none() && !options.operands.is_empty();
        let own = options.operands.get(usize::from(is_file)..).unwrap_or_default();
        self.set_private(b"*", own.to_vec());
        let is_input = options.command.is_none() && options.operands.is_empty();
        let is_on_console = self.machine.is_console(0);
        self.state.is_interactive = options.is_interactive.unwrap_or(is_input && is_on_console);
        self.state.has_keys = self.state.is_interactive && is_on_console;
        for descriptor in OWN {
            if self.machine.copy(descriptor, descriptor).is_ok() {
                self.state.inherited |= 1 << descriptor;
            }
        }
    }

    /// Take an entry of the environment.  With `-v` one that is no function, but is named
    /// as one, is reported.
    fn import(&mut self, name: &[u8], value: &[u8]) {
        let Some(function) = name.strip_prefix(b"fn#") else {
            if !PRIVATE.contains(&name) {
                self.set_private(name, decode(value));
            }
            return;
        };
        if let Parsed::Complete(list, len) = parse(value, true)
            && value[len..].iter().all(|byte| byte.is_ascii_whitespace())
            && let [item] = &list.items[..]
            && let Command::Function { names, body } = &item.command
            && let [name] = &names[..]
            && name == function
        {
            self.state.functions.insert(name.clone(), body.clone());
        } else if self.has_flag(b'v') {
            self.fail(name, &Error::new("not a function"));
        }
    }

    /// Run the profile, and then what the options say.  The interrupt key gives up a
    /// profile that doesn't end.
    fn input(&mut self, options: &Options) -> Run {
        if options.is_login
            && let Some(profile) = self.profile()
        {
            self.claim_keys();
            let text = self.read_file(&profile);
            if let Some(text) = self.check(&profile, text) {
                self.unless_interrupted(|shell| shell.text(&text))?;
            }
        }
        if let Some(command) = &options.command {
            return self.whole(command);
        }
        let Some(file) = options.operands.first() else { return self.standard_input() };
        let text = self.read_file(file);
        let Some(text) = self.check(file, text) else { return Ok(()) };
        self.whole(&text)
    }

    /// The path of the user's profile, or of everybody's when there is none.
    fn profile(&mut self) -> Option<Vec<u8>> {
        let home = self.variable(b"home").first();
        let own = home.map(|home| [&home[..], b"/lib/profile"].concat());
        let paths = own.into_iter().chain([PROFILE.to_vec()]);
        paths.into_iter().find(|path| self.machine.exists(path).unwrap_or(false))
    }

    /// Run a whole script.  An interrupt that an interactive shell gets ends it as if it
    /// were over.
    fn whole(&mut self, text: &[u8]) -> Run {
        self.unless_interrupted(|shell| shell.text(text))
    }

    /// Run commands, and have an interactive shell that gives them up go on.
    fn unless_interrupted(&mut self, run: impl FnOnce(&mut Self) -> Run) -> Run {
        let (conditions, depth) = (self.state.conditions, self.state.depth);
        match run(self) {
            Err(stop @ (Stop::Interrupted | Stop::Failed)) => {
                (self.state.conditions, self.state.depth) = (conditions, depth);
                self.state.children.retain(|child| child.is_background);
                if stop == Stop::Interrupted {
                    let _ = self.machine.write(2, b"\n");
                }
                Ok(())
            }
            result => result,
        }
    }

    /// Run the commands of `text`, up to one that can't be read.
    pub(super) fn text(&mut self, text: &[u8]) -> Run {
        let (mut at, mut line) = (0, 0);
        while at < text.len() {
            let (len, result) = self.next_command(&text[at..], true, &mut line, false);
            result?;
            at += len;
        }
        Ok(())
    }

    /// Run the first line of commands of `input`, and return its length too, which is 0 if
    /// it needs more.  `line` counts the lines before it.  With `is_kept` it goes to the history.
    fn next_command(
        &mut self,
        input: &[u8],
        is_last: bool,
        line: &mut usize,
        is_kept: bool,
    ) -> (usize, Run) {
        let before = *line;
        let (len, commands) = match parse(input, is_last) {
            Parsed::Complete(list, len) => (len, Ok(list)),
            Parsed::NeedMore => return (0, Ok(())),
            Parsed::Error(error) => {
                let lines = input.split_inclusive(|&byte| byte == b'\n');
                let len = lines.take(error.line().unwrap_or(1)).map(<[u8]>::len).sum();
                (len, Err(error))
            }
        };
        *line += input[..len].iter().filter(|&&byte| byte == b'\n').count();
        if self.has_flag(b'v') {
            let _ = self.machine.write(2, &input[..len]);
        }
        let result = match commands {
            Ok(list) => {
                if is_kept && !list.items.is_empty() {
                    self.keep(&input[..len]);
                }
                self.list(&list)
            }
            Err(error) => {
                let number = before + error.line().unwrap_or(1);
                Err(self.give_up(b"", &Error::on_line(number, error.message())))
            }
        };
        (len, result)
    }

    /// Add `command` to the file `$history`, if there is one, as a line in which [`LINE_END`] is
    /// for each newline.  When that fails, the shell says so and keeps no more, but an interrupt
    /// only loses this command.
    fn keep(&mut self, command: &[u8]) {
        let Some(path) = self.variable(b"history").first().cloned() else { return };
        let is_blank = |byte: &u8| matches!(byte, b' ' | b'\t' | b'\n');
        let start = command.iter().position(|byte| !is_blank(byte)).unwrap_or(command.len());
        let end = command.iter().rposition(|byte| !is_blank(byte)).map_or(start, |last| last + 1);
        let mut line = command[start..end].to_vec();
        for byte in line.iter_mut().filter(|byte| **byte == b'\n') {
            *byte = LINE_END;
        }
        line.push(b'\n');
        let status = self.variable(b"status").to_vec();
        let added = self.machine.open_private(&path).and_then(|file| {
            let written = self.machine.write(file, &line);
            self.machine.close(file).and(written)
        });
        if let Err(error) = added
            && error.message() != "interrupted"
        {
            self.fail(&path, &error);
            self.set(b"history", Vec::new());
        }
        self.set_private(b"status", status);
    }

    /// Run what standard input gives, as it gives it.  An interactive shell goes on after
    /// the line that has an error, and drops what it has when it is interrupted.
    fn standard_input(&mut self) -> Run {
        let mut input = Vec::new();
        let mut line = 0;
        let mut is_last = false;
        loop {
            let mut done = 0;
            if !input.is_empty() {
                self.unless_interrupted(|shell| {
                    let is_kept = shell.state.is_interactive;
                    let (len, result) = shell.next_command(&input, is_last, &mut line, is_kept);
                    done = if result == Err(Stop::Interrupted) { input.len() } else { len };
                    result
                })?;
            }
            input.drain(..done);
            if done > 0 && !input.is_empty() {
                continue;
            }
            if is_last {
                return Ok(());
            }
            input.shrink_to(PIECE);
            self.prompt(usize::from(!input.is_empty()));
            is_last = !self.read_more(&mut input)?;
        }
    }

    fn prompt(&mut self, index: usize) {
        if self.state.is_interactive {
            self.claim_keys();
            let prompt = self.variable(b"prompt").get(index).cloned().unwrap_or_default();
            let _ = self.machine.write(2, &prompt);
        }
    }

    /// Read once from standard input, and say whether there was anything.  An interrupt
    /// drops what is there of a command, but not a line that this read got.  The key itself
    /// drops all that was typed before it and not read, so such a line was typed after it, or
    /// was read before it.
    fn read_more(&mut self, input: &mut Vec<u8>) -> Run<bool> {
        let start = input.len();
        match self.note_at_prompt() {
            Err(Stop::Interrupted) => {
                input.clear();
                let _ = self.machine.write(2, b"\n");
                return Ok(true);
            }
            noted => noted?,
        }
        loop {
            if input.try_reserve_exact(PIECE).is_err() {
                self.fail(b"", &Error::new("out of memory"));
                return Err(Stop::Exit);
            }
            input.extend_from_slice(&[0; PIECE]);
            let read = self.machine.read(0, &mut input[start..]);
            input.truncate(start + *read.as_ref().unwrap_or(&0));
            match (read, self.note_at_prompt()) {
                (_, Err(Stop::Interrupted)) => {
                    input.drain(..start);
                    let _ = self.machine.write(2, b"\n");
                    return Ok(true);
                }
                (_, Err(stop)) => return Err(stop),
                (Ok(len), Ok(())) => return Ok(len > 0),
                (Err(error), Ok(())) if error.message() == "interrupted" => {}
                (Err(error), Ok(())) => {
                    self.fail(b"standard input", &error);
                    return Err(Stop::Exit);
                }
            }
        }
    }

    /// Do what a note that came asks for, where there is no line that an error in its
    /// function could end.
    fn note_at_prompt(&mut self) -> Run {
        match self.check_note() {
            Err(Stop::Failed) => Ok(()),
            noted => noted,
        }
    }

    /// All that the file at `path` holds.
    pub(super) fn read_file(&mut self, path: &[u8]) -> Result<Vec<u8>, Error> {
        let file = self.machine.open(path, Mode::Read)?;
        let mut text = Vec::new();
        let result = loop {
            let start = text.len();
            if let Err(error) = text.try_reserve_exact(PIECE) {
                break Err(error.into());
            }
            text.extend_from_slice(&[0; PIECE]);
            match self.machine.read(file, &mut text[start..]) {
                Ok(0) => {
                    text.truncate(start);
                    text.shrink_to_fit();
                    break Ok(());
                }
                Ok(len) => text.truncate(start + len),
                Err(error) => break Err(error),
            }
        };
        let _ = self.machine.close(file);
        result.map(|()| text)
    }
}
