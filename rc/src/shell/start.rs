//! Starting a shell, and reading its commands.

use alloc::{format, vec::Vec};

use super::{Machine, PRIVATE, Run, Shell, State, Stop};
use crate::{Command, Error, Mode, Parsed, World, decode, parse};

/// The bytes that one read of standard input asks for.
const PIECE: usize = 8 * 1024;

/// What the arguments ask for.
#[derive(Default)]
struct Options {
    command: Option<Vec<u8>>,
    is_login: bool,
    is_interactive: bool,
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

/// What was done with some input.
struct Read {
    /// The length of the commands, which is 0 if they need more.
    len: usize,
    /// They have an error of syntax, and didn't run.
    is_wrong: bool,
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
                    b'i' => options.is_interactive = true,
                    b'I' => options.is_interactive = false,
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
        self.state.is_interactive = options.is_interactive;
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
            && let Command::Function { name, body } = &item.command
            && name == function
        {
            self.state.functions.insert(name.clone(), body.clone());
        } else if self.has_flag(b'v') {
            self.fail(name, &Error::new("not a function"));
        }
    }

    /// Run the profile, and then what the options say.
    fn input(&mut self, options: &Options) -> Run {
        if self.state.is_interactive {
            self.machine.claim_console();
        }
        if options.is_login
            && let [home, ..] = self.variable(b"home")
        {
            let profile = [&home[..], b"/lib/profile"].concat();
            if self.machine.exists(&profile).unwrap_or(false) {
                let text = self.read_file(&profile);
                if let Some(text) = self.check(&profile, text) {
                    self.unless_interrupted(|shell| shell.text(&text).map(|_| ()))?;
                }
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

    /// Run a whole script.  An interactive shell goes on to standard input when a note
    /// ends it.
    fn whole(&mut self, text: &[u8]) -> Run {
        self.unless_interrupted(|shell| shell.text(text).map(|_| ()))
    }

    /// Run commands, and have an interrupt that gives them up do no more.
    fn unless_interrupted(&mut self, run: impl FnOnce(&mut Self) -> Run) -> Run {
        let (conditions, depth) = (self.state.conditions, self.state.depth);
        match run(self) {
            Err(Stop::Interrupted) => {
                (self.state.conditions, self.state.depth) = (conditions, depth);
                self.state.children.retain(|child| child.is_background);
                let _ = self.machine.write(2, b"\n");
                Ok(())
            }
            result => result,
        }
    }

    /// Run the commands of `text`, and say whether all of it could be read.
    pub(super) fn text(&mut self, text: &[u8]) -> Run<bool> {
        let (mut at, mut line) = (0, 0);
        while at < text.len() {
            let read = self.next_command(&text[at..], true, &mut line)?;
            if read.is_wrong {
                return Ok(false);
            }
            at += read.len;
        }
        Ok(true)
    }

    /// Run the first line of commands of `input`.  `line` counts the lines before it.
    fn next_command(&mut self, input: &[u8], is_last: bool, line: &mut usize) -> Run<Read> {
        let before = *line;
        let (len, commands) = match parse(input, is_last) {
            Parsed::Complete(list, len) => (len, Ok(list)),
            Parsed::NeedMore => return Ok(Read { len: 0, is_wrong: false }),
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
        let is_wrong = commands.is_err();
        match commands {
            Ok(list) => self.list(&list)?,
            Err(error) => {
                let number = before + error.line().unwrap_or(1);
                self.fail(b"", &Error::on_line(number, error.message()));
            }
        }
        Ok(Read { len, is_wrong })
    }

    /// Run what standard input gives, as it gives it.  An interactive shell goes on after
    /// the line that has an error of syntax, and drops what it has when it is interrupted.
    fn standard_input(&mut self) -> Run {
        let mut input = Vec::new();
        let mut line = 0;
        let mut is_last = false;
        loop {
            let mut read = Read { len: input.len(), is_wrong: false };
            if !input.is_empty() {
                self.unless_interrupted(|shell| {
                    read = shell.next_command(&input, is_last, &mut line)?;
                    Ok(())
                })?;
            }
            if read.is_wrong && !self.state.is_interactive {
                return Err(Stop::Exit);
            }
            input.drain(..read.len);
            if read.len > 0 && !input.is_empty() {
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
            let prompt = self.variable(b"prompt").get(index).cloned().unwrap_or_default();
            let _ = self.machine.write(2, &prompt);
        }
    }

    /// Read once from standard input, and say whether there was anything.  An interrupt
    /// drops what is there of a command.
    fn read_more(&mut self, input: &mut Vec<u8>) -> Run<bool> {
        let start = input.len();
        loop {
            if input.try_reserve_exact(PIECE).is_err() {
                self.fail(b"", &Error::new("out of memory"));
                return Err(Stop::Exit);
            }
            input.resize(start + PIECE, 0);
            let read = self.machine.read(0, &mut input[start..]);
            input.truncate(start + *read.as_ref().unwrap_or(&0));
            match (read, self.check_note()) {
                (_, Err(Stop::Interrupted)) => {
                    input.clear();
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

    /// All that the file at `path` holds.
    pub(super) fn read_file(&mut self, path: &[u8]) -> Result<Vec<u8>, Error> {
        let file = self.machine.open(path, Mode::Read)?;
        let mut text = Vec::new();
        let result = loop {
            let start = text.len();
            if let Err(error) = text.try_reserve_exact(PIECE) {
                break Err(error.into());
            }
            text.resize(start + PIECE, 0);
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
