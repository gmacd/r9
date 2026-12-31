use super::*;
use crate::{HereDocument, print};
use alloc::{
    collections::VecDeque,
    string::{String, ToString},
    vec,
};
use core::cell::RefCell;

mod manual;
mod startup;
mod textmenu;
mod winmenu;

type Bytes = Rc<RefCell<VecDeque<u8>>>;

/// An open file.
#[derive(Clone)]
enum Open {
    Null,
    Reader(Bytes),
    Writer(Bytes),
    /// Standard input, by what each read gives.  A piece that starts with ^ is a note, and
    /// what comes after its line is read all the same.
    Pieces(Rc<RefCell<VecDeque<Vec<u8>>>>),
    File {
        path: String,
        at: Rc<RefCell<usize>>,
        mode: Mode,
    },
}

/// What a process has of its own.
#[derive(Clone)]
struct Process {
    pid: u64,
    descriptors: BTreeMap<u32, Open>,
    environment: BTreeMap<Vec<u8>, Vec<u8>>,
    directory: String,
    ended: VecDeque<(u64, Vec<u8>)>,
    /// Children that read a pipe that this process has yet to write.
    waiting: Vec<Waiting>,
}

type Waiting = (u64, State, Task2, Vec<(u32, u32)>, Process);

/// A [`Task`] with the commands in it.
#[derive(Clone)]
enum Task2 {
    Command(Command),
    List(List),
    Program(Vec<u8>, Vec<u8>, Vec<Vec<u8>>),
    Write(Vec<u8>),
}

/// A system in memory, whose children run when they are started, one at a time.
struct Fake {
    process: Process,
    /// The files, and whether each can be executed.  Directories end in `/`.
    files: BTreeMap<String, (Vec<u8>, bool)>,
    notes: VecDeque<Vec<u8>>,
    last_pid: u64,
    output: Bytes,
    errors: Bytes,
    /// How many children can still be started.
    children_left: usize,
    is_on_console: bool,
    /// How many times a shell took the console's keys.
    claims: usize,
    /// Whether the interrupt key is pressed when the shell looks for a program.
    is_interrupted_early: bool,
    /// How many of the next waits the interrupt key ends.
    interrupts: usize,
    /// How many of the next calls with [`WINDOW`] an interrupt ends.
    window_interrupts: usize,
    /// How many of the next starts of a child an interrupt ends.
    start_interrupts: usize,
}

/// The file with the label of the window, if the shell is in one.  As in a real one a write takes
/// the place of what is there, and a label that a window can't have is refused.
const WINDOW: &str = "/dev/label";

const PROGRAMS: [&str; 16] = [
    "args", "bad", "cat", "copy", "echo", "env", "exit", "false", "fds", "line", "note", "pwd",
    "rc", "true", "warn", "yes",
];

impl Fake {
    fn new(input: &[&str]) -> Fake {
        let mut files = BTreeMap::new();
        for directory in ["/", "/bin/", "/tmp/", "/tmp/d/", "/lib/", "/dev/", "/other/"] {
            files.insert(directory.to_string(), (Vec::new(), false));
        }
        for program in PROGRAMS {
            files.insert(format!("/bin/{program}"), (Vec::new(), true));
        }
        for (path, text) in [
            ("/tmp/a.c", "a\n"),
            ("/tmp/b.c", "b\n"),
            ("/tmp/two", "one\ntwo\n"),
            ("/tmp/script", "echo script $*\nx=script\nfn g {echo g}\nfalse"),
            ("/tmp/wrong", "echo before\necho )\necho after\n"),
            ("/lib/profile", "echo profile\n"),
            ("/tmp/d/in", "in d\n"),
        ] {
            files.insert(path.to_string(), (text.into(), false));
        }
        files.insert("/other/tool".to_string(), (Vec::new(), true));
        let (output, errors) = (Bytes::default(), Bytes::default());
        let pieces = input.iter().map(|piece| piece.as_bytes().to_vec()).collect();
        let descriptors = BTreeMap::from([
            (0, Open::Pieces(Rc::new(RefCell::new(pieces)))),
            (1, Open::Writer(output.clone())),
            (2, Open::Writer(errors.clone())),
        ]);
        let process = Process {
            pid: 1,
            descriptors,
            environment: BTreeMap::new(),
            directory: "/tmp".to_string(),
            ended: VecDeque::new(),
            waiting: Vec::new(),
        };
        let notes = VecDeque::new();
        Fake {
            process,
            files,
            notes,
            last_pid: 1,
            output,
            errors,
            children_left: 1000,
            is_on_console: false,
            claims: 0,
            is_interrupted_early: false,
            interrupts: 0,
            window_interrupts: 0,
            start_interrupts: 0,
        }
    }

    fn path(&self, path: &[u8]) -> Result<String, Error> {
        let path = core::str::from_utf8(path).map_err(|_| Error::new("bad path"))?;
        let whole = if path.starts_with('/') {
            path.to_string()
        } else {
            format!("{}/{path}", self.process.directory)
        };
        let mut parts: Vec<&str> = Vec::new();
        for part in whole.split('/') {
            match part {
                "" | "." => {}
                ".." => {
                    parts.pop();
                }
                _ => parts.push(part),
            }
        }
        Ok(format!("/{}", parts.join("/")))
    }

    /// Fail if an interrupt ends this call, which is with `path`.
    fn interrupt_window(&mut self, path: &str) -> Result<(), Error> {
        if path != WINDOW || self.window_interrupts == 0 {
            return Ok(());
        }
        self.window_interrupts -= 1;
        self.notes.push_back(b"interrupt".to_vec());
        Err(Error::new("interrupted"))
    }

    fn is_directory(&self, path: &str) -> bool {
        self.files.contains_key(&format!("{}/", path.trim_end_matches('/')))
    }

    fn run_child(
        &mut self,
        pid: u64,
        mut state: State,
        task: &Task2,
        copies: Vec<(u32, u32)>,
        process: Process,
        is_background: bool,
    ) {
        let parent = core::mem::replace(&mut self.process, Process { pid, ..process });
        let task = match task {
            Task2::Command(command) => Task::Command(command),
            Task2::List(list) => Task::List(list),
            Task2::Program(name, path, arguments) => Task::Program { name, path, arguments },
            Task2::Write(bytes) => Task::Write(bytes),
        };
        let is_write = matches!(task, Task::Write(_));
        let status = run_job(self, &mut state, &Job { task, copies, is_background });
        self.run_waiting();
        self.process = parent;
        if !is_write {
            self.process.ended.push_back((pid, status));
        }
    }

    fn run_waiting(&mut self) {
        for (pid, state, task, copies, process) in core::mem::take(&mut self.process.waiting) {
            self.run_child(pid, state, &task, copies, process, false);
        }
    }

    fn all_input(&mut self) -> Result<Vec<u8>, Error> {
        let mut input = Vec::new();
        let mut buffer = [0; 100];
        loop {
            match self.read(0, &mut buffer)? {
                0 => return Ok(input),
                len => input.extend_from_slice(&buffer[..len]),
            }
        }
    }

    /// Run a program, whose errors are its status.
    fn program(&mut self, name: &str, arguments: &[Vec<u8>]) -> Result<(), Error> {
        let status = |status: &[u8]| Err(Error::new(String::from_utf8_lossy(status)));
        match name {
            "echo" => self.write(1, &[join(arguments)?, b"\n".to_vec()].concat()),
            "args" | "window" => {
                for argument in arguments {
                    self.write(1, &[b"<", &argument[..], b">"].concat())?;
                }
                self.write(1, b"\n")
            }
            "cat" if arguments.is_empty() => {
                let input = self.all_input()?;
                self.write(1, &input)
            }
            "cat" => {
                for path in arguments {
                    let file = self.open(path, Mode::Read)?;
                    let mut buffer = [0; 1000];
                    loop {
                        match self.read(file, &mut buffer)? {
                            0 => break,
                            len => self.write(1, &buffer[..len])?,
                        }
                    }
                    self.close(file)?;
                }
                Ok(())
            }
            "copy" => {
                let input = self.all_input()?;
                let file = self.open(&arguments[0], Mode::Write)?;
                self.write(file, &input)?;
                self.close(file)
            }
            "env" => {
                let lines = self.process.environment.iter().map(|(name, value)| {
                    let (name, value) = (name.escape_ascii(), value.escape_ascii());
                    format!("{name}={value}\n")
                });
                let lines = lines.collect::<String>();
                self.write(1, lines.as_bytes())
            }
            "exit" => status(arguments.first().map_or(b"", |status| status)),
            "false" => status(b"false"),
            "fds" => {
                let open = self.process.descriptors.keys().map(u32::to_string);
                let open = open.collect::<Vec<_>>().join(" ") + "\n";
                self.write(1, open.as_bytes())
            }
            "line" => {
                let mut byte = [0];
                while self.read(0, &mut byte)? > 0 && byte != *b"\n" {
                    self.write(1, &byte)?;
                }
                self.write(1, b"\n")
            }
            "note" => {
                self.notes.push_back(arguments[0].clone());
                Ok(())
            }
            "pwd" => {
                let directory = format!("{}\n", self.process.directory);
                self.write(1, directory.as_bytes())
            }
            "warn" => self.write(2, &[join(arguments)?, b"\n".to_vec()].concat()),
            "yes" => self.write(1, &b"yes\n".repeat(10_000)),
            "rc" => status(&run(self, b"rc", arguments)),
            _ => Ok(()),
        }
    }
}

impl Directories for Fake {
    fn names(&mut self, directory: &[u8]) -> Result<Vec<Vec<u8>>, Error> {
        let directory = format!("{}/", self.path(directory)?.trim_end_matches('/'));
        let names = self.files.keys().filter_map(|path| path.strip_prefix(&*directory));
        let names = names.map(|name| name.trim_end_matches('/'));
        let names = names.filter(|name| !name.is_empty() && !name.contains('/'));
        Ok(names.map(|name| name.as_bytes().to_vec()).collect())
    }

    fn exists(&mut self, path: &[u8]) -> Result<bool, Error> {
        let path = self.path(path)?;
        Ok(self.files.contains_key(&path) || self.is_directory(&path))
    }
}

impl Machine for Fake {
    fn open_private(&mut self, path: &[u8]) -> Result<u32, Error> {
        self.open(path, Mode::Append)
    }

    fn open(&mut self, path: &[u8], mode: Mode) -> Result<u32, Error> {
        let path = self.path(path)?;
        self.interrupt_window(&path)?;
        let file = if path == "/dev/null" {
            Open::Null
        } else if let Some(number) = path.strip_prefix("/fd/") {
            let number = number.parse().map_err(|_| Error::new("file does not exist"))?;
            let file = self.process.descriptors.get(&number).cloned();
            file.ok_or_else(|| Error::new("file does not exist"))?
        } else {
            let directory = path.rsplit_once('/').map_or("", |split| split.0);
            let is_made = matches!(mode, Mode::Write | Mode::Append);
            if self.is_directory(&path) && mode != Mode::Read {
                return Err(Error::new("file is a directory"));
            }
            if !self.files.contains_key(&path) && !(is_made && self.is_directory(directory)) {
                return Err(Error::new("file does not exist"));
            }
            let file = self.files.entry(path.clone()).or_default();
            if mode == Mode::Write && path != WINDOW {
                file.0.clear();
            }
            let at = if mode == Mode::Append { file.0.len() } else { 0 };
            Open::File { path, at: Rc::new(RefCell::new(at)), mode }
        };
        let free = (0..64).find(|free| !self.process.descriptors.contains_key(free));
        let free = free.ok_or_else(|| Error::new("no free descriptor"))?;
        self.process.descriptors.insert(free, file);
        Ok(free)
    }

    fn pipe(&mut self) -> Result<(u32, u32), Error> {
        let bytes = Bytes::default();
        let reader = self.open(b"/dev/null", Mode::Read)?;
        self.process.descriptors.insert(reader, Open::Reader(bytes.clone()));
        let writer = self.open(b"/dev/null", Mode::Read)?;
        self.process.descriptors.insert(writer, Open::Writer(bytes));
        Ok((reader, writer))
    }

    fn copy(&mut self, from: u32, to: u32) -> Result<(), Error> {
        let file = self.process.descriptors.get(&from).cloned();
        let file = file.ok_or_else(|| Error::new("bad file descriptor"))?;
        self.process.descriptors.insert(to, file);
        Ok(())
    }

    fn close(&mut self, descriptor: u32) -> Result<(), Error> {
        let closed = self.process.descriptors.remove(&descriptor);
        closed.map(|_| ()).ok_or_else(|| Error::new("bad file descriptor"))
    }

    fn read(&mut self, descriptor: u32, buffer: &mut [u8]) -> Result<usize, Error> {
        let file = self.process.descriptors.get(&descriptor).cloned();
        match file.ok_or_else(|| Error::new("bad file descriptor"))? {
            Open::Null => Ok(0),
            Open::Reader(bytes) => {
                let mut bytes = bytes.borrow_mut();
                let len = bytes.len().min(buffer.len());
                buffer.iter_mut().zip(bytes.drain(..len)).for_each(|(to, from)| *to = from);
                Ok(len)
            }
            Open::Pieces(pieces) => {
                let mut pieces = pieces.borrow_mut();
                let Some(mut piece) = pieces.pop_front() else { return Ok(0) };
                if piece.starts_with(b"^") {
                    let end = piece.iter().position(|&byte| byte == b'\n');
                    let rest = piece.split_off(end.map_or(piece.len(), |end| end + 1));
                    let note = piece.strip_suffix(b"\n").unwrap_or(&piece);
                    self.notes.push_back(note[1..].to_vec());
                    if rest.is_empty() {
                        return Err(Error::new("interrupted"));
                    }
                    piece = rest;
                }
                let len = piece.len().min(buffer.len());
                buffer[..len].copy_from_slice(&piece[..len]);
                let rest = piece.split_off(len);
                if !rest.is_empty() {
                    pieces.push_front(rest);
                }
                Ok(len)
            }
            Open::File { path, at, mode: Mode::Read | Mode::ReadWrite } => {
                self.interrupt_window(&path)?;
                let rest = &self.files[&path].0;
                let mut at = at.borrow_mut();
                let rest = &rest[(*at).min(rest.len())..];
                let len = rest.len().min(buffer.len());
                buffer[..len].copy_from_slice(&rest[..len]);
                *at += len;
                Ok(len)
            }
            Open::File { .. } | Open::Writer(_) => Err(Error::new("file not open for that")),
        }
    }

    fn write(&mut self, descriptor: u32, bytes: &[u8]) -> Result<(), Error> {
        let file = self.process.descriptors.get(&descriptor).cloned();
        match file.ok_or_else(|| Error::new("bad file descriptor"))? {
            Open::Null => {}
            Open::Writer(to) => to.borrow_mut().extend(bytes),
            Open::File { path, mode, .. } if mode != Mode::Read && path == WINDOW => {
                self.interrupt_window(&path)?;
                let label = bytes.strip_suffix(b"\n").unwrap_or(bytes);
                let text = core::str::from_utf8(label).map_err(|_| Error::new("bad argument"))?;
                if text.len() > 64 || text.contains(char::is_control) {
                    return Err(Error::new("bad argument"));
                }
                let written = [label, b"\n"].concat();
                self.files.insert(path, (written, false));
            }
            Open::File { path, at, mode } if mode != Mode::Read => {
                let file = &mut self.files.entry(path).or_default().0;
                let mut at = at.borrow_mut();
                file.resize(file.len().max(*at + bytes.len()), 0);
                file[*at..][..bytes.len()].copy_from_slice(bytes);
                *at += bytes.len();
            }
            _ => return Err(Error::new("file not open for that")),
        }
        Ok(())
    }

    fn change_directory(&mut self, path: &[u8]) -> Result<(), Error> {
        let path = self.path(path)?;
        if !self.is_directory(&path) {
            let is_file = self.files.contains_key(&path);
            let error = if is_file { "not a directory" } else { "file does not exist" };
            return Err(Error::new(error));
        }
        self.process.directory = path;
        Ok(())
    }

    fn is_program(&mut self, path: &[u8]) -> bool {
        if core::mem::take(&mut self.is_interrupted_early) {
            self.notes.push_back(b"interrupt".to_vec());
        }
        self.path(path).is_ok_and(|path| self.files.get(&path).is_some_and(|file| file.1))
    }

    fn start(&mut self, state: &mut State, job: &Job) -> Result<u64, Error> {
        if let Some(left) = self.start_interrupts.checked_sub(1) {
            self.start_interrupts = left;
            self.notes.push_back(b"interrupt".to_vec());
        }
        if !self.notes.is_empty() {
            return Err(Error::new("interrupted"));
        }
        if self.process.ended.len() == 60 {
            return Err(Error::new("no processes"));
        }
        self.children_left =
            self.children_left.checked_sub(1).ok_or_else(|| Error::new("no processes"))?;
        self.last_pid += 1;
        let pid = self.last_pid;
        let process =
            Process { ended: VecDeque::new(), waiting: Vec::new(), ..self.process.clone() };
        let task = match job.task {
            Task::Command(command) => Task2::Command(command.clone()),
            Task::List(list) => Task2::List(list.clone()),
            Task::Program { name, path, arguments } => {
                Task2::Program(name.to_vec(), path.to_vec(), arguments.to_vec())
            }
            Task::Write(bytes) => Task2::Write(bytes.to_vec()),
        };
        let input = job.copies.iter().find(|copy| copy.1 == 0);
        let input = input.and_then(|copy| self.process.descriptors.get(&copy.0));
        let is_early = matches!(input, Some(Open::Reader(reader))
        if self.process.descriptors.values().any(|file| {
            matches!(file, Open::Writer(writer) if Rc::ptr_eq(reader, writer))
        }));
        if is_early {
            let copies = job.copies.clone();
            self.process.waiting.push((pid, state.clone(), task, copies, process));
        } else {
            let (state, copies) = (state.clone(), job.copies.clone());
            self.run_child(pid, state, &task, copies, process, job.is_background);
        }
        Ok(pid)
    }

    fn exec(&mut self, path: &[u8], arguments: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
        if !self.exists(path)? {
            return Err(Error::new("file does not exist"));
        }
        if !self.is_program(path) || path.ends_with(b"/bad") {
            return Err(Error::new("exec header invalid"));
        }
        let path = self.path(path)?;
        let name = path.rsplit('/').next().unwrap_or_default();
        let result = self.program(name, arguments);
        Ok(result.err().map_or(Vec::new(), |error| error.message().into()))
    }

    fn has_ended(&mut self, pid: u64) -> bool {
        self.process.ended.iter().any(|ended| ended.0 == pid)
    }

    fn wait(&mut self) -> Result<Waited, Error> {
        if self.interrupts > 0 {
            self.interrupts -= 1;
            self.notes.push_back(b"interrupt".to_vec());
        }
        if !self.notes.is_empty() {
            return Ok(Waited::Interrupted);
        }
        self.run_waiting();
        let ended = self.process.ended.pop_front();
        Ok(ended.map_or(Waited::Nobody, |(pid, status)| Waited::Ended(pid, status)))
    }

    fn rfork(&mut self, letters: &[u8]) -> Result<(), Error> {
        let is_known = letters.iter().all(|letter| b"nNeEsfF".contains(letter));
        if is_known { Ok(()) } else { Err(Error::new("bad flags")) }
    }

    fn environment(&mut self) -> Result<Vec<Entry>, Error> {
        Ok(self.process.environment.clone().into_iter().collect())
    }

    fn set_environment(&mut self, name: &[u8], value: Option<&[u8]>) -> Result<(), Error> {
        match value {
            Some(_) if name.contains(&b'/') => return Err(Error::new("bad variable name")),
            Some(value) if value.len() > 200 => return Err(Error::new("value too long")),
            Some(value) => {
                self.process.environment.insert(name.to_vec(), value.to_vec());
            }
            None => {
                self.process.environment.remove(name);
            }
        }
        Ok(())
    }

    fn claim_console(&mut self) {
        self.claims += 1;
    }

    fn is_console(&mut self, descriptor: u32) -> bool {
        descriptor == 0 && self.is_on_console
    }

    fn take_note(&mut self) -> Option<Vec<u8>> {
        self.notes.pop_front()
    }

    fn pid(&self) -> u64 {
        self.process.pid
    }
}

/// What a shell printed and its status.
fn outcome(fake: &mut Fake, arguments: &[&str]) -> (String, String, String) {
    let arguments: Vec<_> = arguments.iter().map(|text| text.as_bytes().to_vec()).collect();
    let status = run(fake, b"rc", &arguments);
    fake.run_waiting();
    let text = |bytes: &Bytes| {
        String::from_utf8_lossy(&bytes.borrow().iter().copied().collect::<Vec<_>>()).into_owned()
    };
    let status = String::from_utf8_lossy(&status).into_owned();
    (text(&fake.output), text(&fake.errors), status)
}

/// Rows of a script, its output, its diagnostics and its status.
type Rows<'a> = &'a [(&'a str, &'a str, &'a str, &'a str)];

/// Rows of arguments, what each read of standard input gives, and the outcome.
type InputRows<'a> = &'a [(&'a [&'a str], &'a [&'a str], (&'a str, &'a str, &'a str))];

/// Run each script with `rc flags -c script one two`, and see that it leaves no
/// descriptor of the shell's own open.  Miri takes every fourth.
#[track_caller]
fn check_flags(flags: &[&str], rows: Rows) {
    let mut wrong = String::new();
    let step = if cfg!(miri) { 4 } else { 1 };
    for &(script, output, errors, status) in rows.iter().step_by(step) {
        let mut fake = Fake::new(&["input\nmore\n"]);
        let found = outcome(&mut fake, &[flags, &["-c", script, "one", "two"]].concat());
        let is_right = (&*found.0, &*found.1, &*found.2) == (output, errors, status);
        let is_open = fake.process.descriptors.keys().any(|open| OWN.contains(open));
        if !is_right || is_open {
            wrong += &format!("{script:?}: {found:?}, open: {is_open}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

#[track_caller]
fn check(rows: Rows) {
    check_flags(&[], rows);
}

#[test]
fn simple_commands_run() {
    check(&[
        ("", "", "", ""),
        ("echo a 'b c'", "a b c\n", "", ""),
        ("args a 'b c' ''", "<a><b c><>\n", "", ""),
        ("true", "", "", ""),
        ("false", "", "", "false"),
        ("exit 'a b'", "", "", "a b"),
        ("false; true", "", "", ""),
        ("false; echo $status", "false\n", "", ""),
        ("true; args $status", "<>\n", "", ""),
        ("args $status", "<>\n", "", ""),
        ("echo a; echo b\necho c", "a\nb\nc\n", "", ""),
        ("none a", "", "rc: none: file does not exist\n", "file does not exist"),
        ("none; echo $status", "file does not exist\n", "rc: none: file does not exist\n", ""),
        ("/bin/echo a", "a\n", "", ""),
        ("./none", "", "rc: ./none: file does not exist\n", "file does not exist"),
        ("./a.c", "", "rc: ./a.c: file is not executable\n", "file is not executable"),
        ("d/in", "", "rc: d/in: file is not executable\n", "file is not executable"),
        ("a.c", "", "rc: a.c: file is not executable\n", "file is not executable"),
        ("path=/bin a.c", "", "rc: a.c: file does not exist\n", "file does not exist"),
        ("bad", "", "rc: bad: exec header invalid\n", "exec header invalid"),
        ("tool", "", "rc: tool: file does not exist\n", "file does not exist"),
        ("path=(/other /bin) echo a; path=/other tool", "a\n", "", ""),
        ("path=/other; tool; true", "", "rc: true: file does not exist\n", "file does not exist"),
        ("path=(); echo", "", "rc: echo: file does not exist\n", "file does not exist"),
        ("$none", "", "", ""),
        ("false; $none; args $status", "<>\n", "", ""),
        ("''", "", "rc: file does not exist\n", "file does not exist"),
        ("x=(echo a b); $x c", "a b c\n", "", ""),
        ("echo *.c", "a.c b.c\n", "", ""),
        ("echo '*'.c *.x", "*.c *.x\n", "", ""),
        ("echo a^(b c)", "ab ac\n", "", ""),
        (
            "echo (a b)^(c d e); echo $status",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        ("echo $$none", "", "rc: variable name not singleton\n", "variable name not singleton"),
        ("echo a\0b", "", "rc: null in argument\n", "null in argument"),
        ("cat", "input\nmore\n", "", ""),
    ]);
}

#[test]
fn variables_have_scopes() {
    check(&[
        ("x=a; echo $x", "a\n", "", ""),
        ("x=(a b) y=$x; args $#y $y(2)", "<2><b>\n", "", ""),
        ("x=a; x=b echo $x; echo $x", "b\na\n", "", ""),
        ("x=b echo $x; args $#x", "b\n<0>\n", "", ""),
        ("x=a; x=(); args $#x", "<0>\n", "", ""),
        ("x=1; {x=2}; echo $x", "2\n", "", ""),
        ("x=1; @{x=2; echo $x}; echo $x", "2\n1\n", "", ""),
        ("x=1; x=2 {echo $x; x=3; echo $x}; echo $x", "2\n3\n1\n", "", ""),
        ("x=1 y=$x echo $y; args $y", "1\n\n", "", ""),
        ("fn f {x=2}; x=1; f; echo $x", "2\n", "", ""),
        ("fn f {echo $x}; x=1; x=2 f; echo $x", "2\n1\n", "", ""),
        ("x=1; echo a | x=2; echo $x", "1\n", "", ""),
        ("x=1; x=2 &\nwait; echo $x", "1\n", "", ""),
        ("x=1; y=`{x=2; echo $x}; echo $x $y", "1 2\n", "", ""),
        ("x=y; y=z; echo $$x", "z\n", "", ""),
        ("x=*.c; echo $x; args $#x", "a.c b.c\n<2>\n", "", ""),
        ("echo $* $1 $2; args $3", "one two one two\n\n", "", ""),
        ("*=(a b c); echo $3 $#*", "c 3\n", "", ""),
        ("echo $pid", "1\n", "", ""),
        ("args $ifs $path $prompt", "< \t\n><.></bin><% >< >\n", "", ""),
        ("status=x; echo $status", "x\n", "", ""),
        ("status=x true; args $status", "<>\n", "", ""),
        ("false; x=1; args $status", "<>\n", "", ""),
        ("x=`{false}; echo $status", "false\n", "", ""),
        ("x=`{echo a} y=`{exit b}; echo $x $status", "a b\n", "", ""),
        (
            "x=(a b)^(c d e); echo $status $#x",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        (
            "x=1; x=2 y=(a b)^(c d e) echo no; echo $x",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        ("x=1; x=2 for(i in a) echo $x; echo $x", "2\n1\n", "", ""),
        ("x=1; x=2 if(~ $x 2) echo yes; echo $x", "yes\n1\n", "", ""),
    ]);
}

#[test]
fn control_flows() {
    check(&[
        ("if(true) echo a", "a\n", "", ""),
        ("if(false) echo a; args $status", "<>\n", "", ""),
        ("if(false; true) echo a", "a\n", "", ""),
        ("if() echo a", "a\n", "", ""),
        ("if(true) false; echo $status", "false\n", "", ""),
        ("if(true) echo a\nif not echo b", "a\n", "", ""),
        ("if(false) echo a\nif not echo b", "b\n", "", ""),
        ("if(exit 'x y') echo a; if not echo b", "", "", "x y"),
        ("if(/bin/exit x) echo a; if not echo $status", "x\n", "", ""),
        ("if(false) echo a; if not if(true) echo b; if not echo c", "b\n", "", ""),
        ("if(false) echo a; if not if(false) echo b; if not echo c", "c\n", "", ""),
        ("if(true) echo a; if not if(false) echo b; if not echo c", "a\n", "", ""),
        ("if(true) {if(false) echo a}; if not echo b", "", "", ""),
        ("if(false) {if(true) echo a}; if not echo b", "b\n", "", ""),
        ("if not echo a", "", "rc: if not does not follow if\n", "if not does not follow if"),
        (
            "if(false) echo a; echo b; if not echo c",
            "b\n",
            "rc: if not does not follow if\n",
            "if not does not follow if",
        ),
        ("if(true) x=1 && echo a", "a\n", "", ""),
        ("for(i in a b c) echo $i", "a\nb\nc\n", "", ""),
        ("for(i in a b) echo $i; echo $i", "a\nb\nb\n", "", ""),
        ("for(i) echo $i", "one\ntwo\n", "", ""),
        ("false; for(i in ()) echo $i; args $status", "<>\n", "", ""),
        ("for(i in a b) /bin/exit $i", "", "", "b"),
        ("for(i in *.c) for(j in 1 2) echo $i^$j", "a.c1\na.c2\nb.c1\nb.c2\n", "", ""),
        (
            "for(i in (a b)^()) echo a",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        ("x=(a b c); while(! ~ $#x 0) {echo $x(1); x=$x(2-)}", "a\nb\nc\n", "", ""),
        ("while(false) echo a; args $status", "<>\n", "", ""),
        ("x=(); while(! ~ $x 1) {x=1; false}; echo $status", "false\n", "", ""),
        ("while() exit a", "", "", "a"),
        ("switch(abc){case x; echo x; case a*; echo a; echo b; case *; echo c}", "a\nb\n", "", ""),
        ("switch(a/.b){case */.b x; echo yes}", "yes\n", "", ""),
        ("switch(b){case a b c; echo yes}", "yes\n", "", ""),
        ("false; switch(b){case a; echo a}; args $status", "<>\n", "", ""),
        ("switch('*'){case '*'; echo star}; switch(a){case '*'; echo star}", "star\n", "", ""),
        ("x=(p q); switch($x){case q; echo q}", "q\n", "", ""),
        ("switch(){case *; echo a}", "", "rc: line 1: unexpected )\n", "line 1: unexpected )"),
        ("switch(()){case *; echo a}", "", "", ""),
        (
            "switch(a){case (a b)^(); echo a}; echo $status",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
        ("true && echo a", "a\n", "", ""),
        ("false && echo a", "", "", "false"),
        ("false || echo a", "a\n", "", ""),
        ("true || echo a", "", "", ""),
        ("false && echo a || echo b", "b\n", "", ""),
        ("true || echo a && echo b", "b\n", "", ""),
        ("false || false && echo a || echo c", "c\n", "", ""),
        ("! true", "", "", "false"),
        ("! false", "", "", ""),
        ("! true && echo a; ! false && echo b", "b\n", "", ""),
        ("! ! false; args $status", "<false>\n", "", ""),
        ("{}; args $status; {echo a; false}", "<>\na\n", "", "false"),
        ("false; {echo $status}", "false\n", "", ""),
        ("@ {exit a}; echo $status", "a\n", "", ""),
        ("@ false", "", "", "false"),
        ("@ cd d; pwd; @ {cd d; pwd}", "/tmp\n/tmp/d\n", "", ""),
        ("echo a; exit; echo b", "a\n", "", ""),
        ("false; exit", "", "", "false"),
        ("for(i in a b) {echo $i; exit c}", "a\n", "", "c"),
        ("~ a a", "", "", ""),
        ("~ a b", "", "", "no match"),
        ("~ abc x a*", "", "", ""),
        ("~ (a b) b", "", "", ""),
        ("~ () *", "", "", "no match"),
        ("~ a", "", "", "no match"),
        ("~ *.c a.c", "", "", ""),
        ("~ '*' '*'; ~ a '*'", "", "", "no match"),
        (
            "~ (a b)^() a",
            "",
            "rc: mismatched list lengths in concatenation\n",
            "mismatched list lengths in concatenation",
        ),
    ]);
}

#[test]
fn pipelines_join_commands() {
    check(&[
        ("echo a | cat", "a\n", "", ""),
        ("echo a | cat | cat | cat", "a\n", "", ""),
        ("echo a | cat; echo $status", "a\n|\n", "", ""),
        ("exit a | true | exit b", "", "", "a||b"),
        ("false | true && echo a; true | true && echo b", "b\n", "", ""),
        ("true | true | true || echo a", "", "", ""),
        ("! true | true; ! false | true", "", "", ""),
        ("{echo a; echo b} | cat", "a\nb\n", "", ""),
        ("echo a | {line; line}", "a\n\n", "", ""),
        ("cat two | {line; line}", "one\ntwo\n", "", ""),
        ("fn f {cat; echo f}; echo a | f", "a\nf\n", "", ""),
        ("echo a | for(i in 1 2) line", "a\n\n", "", ""),
        ("warn a |[2] cat", "a\n", "", ""),
        ("{echo a; warn b} |[2] {line >[1=2]}", "a\n", "b\n", ""),
        ("echo a |[3=1] cat <[0=3]", "a\n", "", ""),
        ("{echo a >[1=4]} |[5=4] cat <[0=5]", "a\n", "", ""),
        ("echo a |[40] cat", "", "rc: descriptor too large\n", "descriptor too large"),
        ("echo a >x | cat; cat x", "a\n", "", ""),
        ("fds | cat", "0 1 2\n", "", ""),
        ("true | fds", "0 1 2\n", "", ""),
        ("true | fds | cat", "0 1 2\n", "", ""),
        ("none | cat", "", "rc: none: file does not exist\n", "file does not exist|"),
        ("echo a | x=1 cat", "a\n", "", ""),
        ("echo a | exec cat", "a\n", "", ""),
        ("@ {echo a | cat} | cat", "a\n", "", ""),
    ]);
}

#[test]
fn redirections_are_made_and_undone() {
    check(&[
        ("echo a >x; cat x", "a\n", "", ""),
        ("echo a >x; echo b >>x; cat <x", "a\nb\n", "", ""),
        ("echo a >>x; echo b >x; cat x", "b\n", "", ""),
        ("cat <two", "one\ntwo\n", "", ""),
        ("cat <none; echo $status", "", "rc: none: file does not exist\n", "file does not exist"),
        ("echo a >none/x", "", "rc: none/x: file does not exist\n", "file does not exist"),
        ("echo a >none/x\necho b", "", "rc: none/x: file does not exist\n", "file does not exist"),
        ("@ echo a >none/x\necho b", "b\n", "rc: none/x: file does not exist\n", ""),
        ("warn a >[2]x; echo b; cat x", "b\na\n", "", ""),
        ("warn a >x >[2=1]; cat x", "a\n", "", ""),
        ("warn a >[2=1] >x; echo b; cat x", "a\nb\n", "", ""),
        ("{echo a; warn b} >x >[2=1]; cat x", "a\nb\n", "", ""),
        ("echo a >[1=2]", "", "a\n", ""),
        ("echo a >[1=]; echo $status; echo b", "bad file descriptor\nb\n", "", ""),
        ("echo a >[3=1] >[1=3] >[3=]; fds", "a\n0 1 2\n", "", ""),
        ("fds >[7=1]; fds", "0 1 2 7\n0 1 2\n", "", ""),
        ("fds >[31=1]", "0 1 2 31\n", "", ""),
        ("echo a >[2=9]", "", "rc: 9: bad file descriptor\n", "bad file descriptor"),
        ("echo a >[32=1]", "", "rc: 1: descriptor too large\n", "descriptor too large"),
        ("echo a >[1=63]", "", "rc: 63: descriptor too large\n", "descriptor too large"),
        ("line <two; line", "one\ninput\n", "", ""),
        ("{line; line} <two", "one\ntwo\n", "", ""),
        ("line <>two", "one\n", "", ""),
        ("echo ONE <>[1]two; cat two", "ONE\ntwo\n", "", ""),
        ("echo a <>none", "", "rc: none: file does not exist\n", "file does not exist"),
        ("fn f {echo f; false}; f >x; echo $status; cat x", "false\nf\n", "", ""),
        ("whatis cd >x; echo a; cat x", "a\nbuiltin cd\n", "", ""),
        ("if(true) {echo a} >x; echo b; cat x", "b\na\n", "", ""),
        (">x for(i in 1 2) echo $i; cat x", "1\n2\n", "", ""),
        (">x ~ a b; echo $status", "no match\n", "", ""),
        (">x; echo a; cat x >[1=2]", "a\n", "", ""),
        ("exec >x; echo a; cat x >[1=2]", "", "a\n", ""),
        ("x=1 exec >y; echo $x; cat y >[1=2]", "", "1\n", ""),
        ("{>x; echo a}; {echo b >[1=2]} >y; echo c; cat x >[1=2]", "a\nc\n", "b\n", ""),
        ("{exec >x; echo a} >y; echo b; cat x y", "b\na\n", "", ""),
        (">x <none; echo a", "", "rc: none: file does not exist\n", "file does not exist"),
        (
            ">[5]x; fds; echo a >[1=5]; cat x",
            "0 1 2\n",
            "rc: 5: bad file descriptor\n",
            "bad file descriptor",
        ),
        (
            "echo a >(x y)",
            "",
            "rc: redirection needs one file name\n",
            "redirection needs one file name",
        ),
        (
            "echo a >()",
            "",
            "rc: redirection needs one file name\n",
            "redirection needs one file name",
        ),
        (
            "echo a >*.c; echo b >t*; cat two",
            "",
            "rc: redirection needs one file name\n",
            "redirection needs one file name",
        ),
        ("x=y echo $x >$x; cat y", "y\n", "", ""),
        ("echo a >/bin", "", "rc: /bin: file is a directory\n", "file is a directory"),
        ("echo a >/dev/null", "", "", ""),
    ]);
}

#[test]
fn here_documents_are_read() {
    check(&[
        ("cat <<E\na $1 $x\nE", "a one \n", "", ""),
        ("x=(a b); cat <<E; echo b\n$x^c $#x\nE\n", "a bc $#x\nb\n", "", ""),
        ("cat <<'E'\na $1\nE\n", "a $1\n", "", ""),
        ("cat <<E >x\na\nE\ncat x", "a\n", "", ""),
        ("cat <<E | cat\na\nE\n", "a\n", "", ""),
        ("{line; line} <<E\na\nb\nE\n", "a\nb\n", "", ""),
        ("fn f {cat <<E\n$1\nE\n}; f a; f b", "a\nb\n", "", ""),
        ("cat <[0=5] <<[5]E\na\nE\n", "", "rc: 5: bad file descriptor\n", "bad file descriptor"),
        ("cat <<[5]E <[0=5]\na\nE\n", "a\n", "", ""),
        ("true <<E; echo $status^.\na\nE\n", ".\n", "", ""),
        ("fds <<E\na\nE", "0 1 2\n", "", ""),
        ("line <<E; line\na\nb\nE", "a\ninput\n", "", ""),
        (
            "cat <<E\na\n",
            "",
            "rc: line 2: unexpected end of input\n",
            "line 2: unexpected end of input",
        ),
    ]);
}

#[test]
fn commands_are_arguments() {
    check(&[
        ("echo `{echo a b; echo c}", "a b c\n", "", ""),
        ("args `{cat two}", "<one><two>\n", "", ""),
        ("ifs='' {args `{cat two}}", "<one\ntwo\n>\n", "", ""),
        ("ifs=o args `{cat two}", "<ne\ntw><\n>\n", "", ""),
        ("args `{true} a", "<a>\n", "", ""),
        ("args `{none}", "\n", "rc: none: file does not exist\n", ""),
        ("echo `{echo `{echo a}}", "a\n", "", ""),
        ("echo `{fds}", "0 1 2\n", "", ""),
        ("`{echo echo a}", "a\n", "", ""),
        ("echo `{exit x} $status", "\n", "", ""),
        ("cat <{echo a} <{echo b}", "a\nb\n", "", ""),
        ("args <{true}", "</fd/63>\n", "", ""),
        ("args <{true} >{true} <{true}", "</fd/63></fd/61></fd/62>\n", "", ""),
        ("cat two | copy >{cat >x}; wait; cat x", "one\ntwo\n", "", ""),
        ("fn f {cat $1; echo $status}; f <{echo a}", "a\n\n", "", ""),
        ("fds <{fds}; fds", "0 1 2 63\n0 1 2\n", "", ""),
        ("cat <{cat <{echo a}}", "a\n", "", ""),
        ("x=<{echo a}; cat $x", "", "", "file does not exist"),
        ("cat <{echo a} | cat", "a\n", "", ""),
        ("for(i in <{echo a}) cat $i", "a\n", "", ""),
        ("cat < <{echo a}", "a\n", "", ""),
    ]);
}

#[test]
#[cfg_attr(miri, ignore)]
fn a_large_output_is_read() {
    check(&[
        ("yes | line", "yes\n", "", ""),
        ("x=`{yes}; echo $#x", "10000\n", "rc: x: value too long\n", ""),
    ]);
}

#[test]
fn functions_run() {
    check(&[
        ("fn f {echo $#* $*}; f a b; echo $*", "2 a b\none two\n", "", ""),
        ("fn f {echo f}; fn f; f", "", "rc: f: file does not exist\n", "file does not exist"),
        ("fn f {*=x; echo $*}; f a; echo $*", "x\none two\n", "", ""),
        ("fn f {if(! ~ $#* 0) {echo $1; shift; f $*}}; f a b c", "a\nb\nc\n", "", ""),
        ("fn echo {builtin echo x $*}; echo a", "x a\n", "", ""),
        ("fn cd {echo $*}; cd /; builtin cd /; pwd", "/\n/\n", "", ""),
        ("fn f {false}; f; echo $status", "false\n", "", ""),
        ("fn f {exit x; echo no}; f; echo no", "", "", "x"),
        ("fn f {}; false; f; args $status", "<>\n", "", ""),
        ("fn f {fn g {echo g}}; f; g", "g\n", "", ""),
        ("fn f {fn f {echo b}; echo a}; f; f", "a\nb\n", "", ""),
        ("false; fn f {}; args $status", "<>\n", "", ""),
        (
            "fn f {f}; f; echo no",
            "",
            "rc: commands nested too deeply\n",
            "commands nested too deeply",
        ),
        (
            "fn f {eval f}; f; echo no",
            "",
            "rc: commands nested too deeply\n",
            "commands nested too deeply",
        ),
        ("fn f {echo a >x; cat x}; f | cat", "a\n", "", ""),
        ("fn 'a b' {echo ab}; 'a b'", "ab\n", "", ""),
        ("fn sigexit {echo bye $status}; false", "bye false\n", "", "false"),
        ("fn sigexit {echo bye}; exit x", "bye\n", "", "x"),
        ("fn sigexit {exit y}; exit x", "", "", "y"),
        ("fn sigexit {echo bye}; @ true; echo a | cat", "a\nbye\n", "", ""),
        ("fn sigexit {echo bye}; exec true", "", "", ""),
    ]);
}

#[test]
fn builtins_run() {
    check(&[
        (". script a b; echo $status $x $*; g", "script a b\nfalse script one two\ng\n", "", ""),
        (". /tmp/script", "script\n", "", "false"),
        (
            "path=/tmp; cd /; . script >/dev/null; builtin pwd",
            "",
            "rc: echo: file does not exist\nrc: false: file does not exist\nrc: pwd: file does not exist\n",
            "file does not exist",
        ),
        (". none; echo $status", "file does not exist\n", "rc: .: none: file does not exist\n", ""),
        (".", "", "rc: .: missing file name\n", "missing file name"),
        (". wrong; echo $status", "before\n", "rc: line 2: unexpected )\n", "line 2: unexpected )"),
        (". <{echo exit z}; echo no", "", "", "z"),
        ("builtin echo a", "a\n", "", ""),
        ("builtin builtin ~ a a; builtin ~ a b*", "", "", "no match"),
        ("builtin ~ ab a*", "", "", ""),
        ("builtin; args $status", "<>\n", "", ""),
        ("x='~'; $x a a; echo $status^.; $x a '*'; echo $status", ".\nno match\n", "", ""),
        ("cd d; pwd; cat in", "/tmp/d\nin d\n", "", ""),
        (
            "cd none; echo $status; pwd",
            "none: file does not exist\n/tmp\n",
            "rc: cd: none: file does not exist\n",
            "",
        ),
        ("cd two", "", "rc: cd: two: not a directory\n", "two: not a directory"),
        ("cd", "", "rc: cd: no $home\n", "no $home"),
        ("home=/lib; cd; pwd", "/lib\n", "", ""),
        ("home=/none; cd", "", "rc: cd: file does not exist\n", "file does not exist"),
        ("cd a b", "", "rc: cd: too many arguments\n", "too many arguments"),
        ("cdpath=(/none /tmp); cd /; cd d; pwd", "/tmp/d\n/tmp/d\n", "", ""),
        ("cdpath=/; cd bin; pwd; cd ../tmp; pwd", "/bin\n/bin\n/tmp\n", "", ""),
        ("cdpath=/; cd d; pwd", "/tmp/d\n", "", ""),
        ("eval echo a ';' echo b", "a\nb\n", "", ""),
        ("x='$1'; eval echo $x", "one\n", "", ""),
        ("eval 'y=2'; echo $y; eval; args $status", "2\n<>\n", "", ""),
        (
            "eval 'echo ('; echo $status",
            "",
            "rc: line 1: unexpected end of input\n",
            "line 1: unexpected end of input",
        ),
        ("eval exit a; echo no", "", "", "a"),
        ("exec echo a; echo b", "a\n", "", ""),
        ("exec false", "", "", "false"),
        ("exec none; echo $status", "file does not exist\n", "rc: none: file does not exist\n", ""),
        (
            "exec ./a.c; echo $status",
            "file is not executable\n",
            "rc: ./a.c: file is not executable\n",
            "",
        ),
        ("exec bad; echo no", "", "rc: bad: exec header invalid\n", "exec header invalid"),
        ("exec echo a >x", "", "", ""),
        ("exec fds <two", "0 1 2\n", "", ""),
        ("exec; echo a", "a\n", "", ""),
        ("exit a b", "", "", "a"),
        (
            "flag e; echo $status; flag x +; flag x; args $status; flag x -",
            "flag not set\n<>\n",
            "flag x\nargs ''\nflag x -\n",
            "",
        ),
        ("flag e +; false; echo no", "", "", "false"),
        ("flag", "", "rc: flag: needs a flag, and + or -\n", "needs a flag, and + or -"),
        ("flag e x", "", "rc: flag: needs a flag, and + or -\n", "needs a flag, and + or -"),
        ("flag ee", "", "rc: flag: bad flag\n", "bad flag"),
        ("flag 1", "", "rc: flag: bad flag\n", "bad flag"),
        ("flag c", "", "", ""),
        ("rfork s; args $status", "<>\n", "", ""),
        ("rfork; echo $status", "\n", "", ""),
        ("rfork nNeEsfF; echo $status", "\n", "", ""),
        ("rfork m; echo $status", "bad flags\n", "rc: rfork: bad flags\n", ""),
        ("shift; echo $*; shift; args $*; shift; args $status", "two\n\n<>\n", "", ""),
        ("*=(a b c); shift 2; echo $*; shift 9; args $*", "c\n\n", "", ""),
        ("shift 0; echo $*", "one two\n", "", ""),
        ("shift x", "", "rc: shift: bad number\n", "bad number"),
        ("x=(a 'b c'); whatis x", "x=(a 'b c')\n", "", ""),
        ("x=a; whatis x cd echo", "x=a\nbuiltin cd\n/bin/echo\n", "", ""),
        ("fn f {a|b}; f=1; whatis f", "f=1\nfn f {\n\ta | b\n}\n", "", ""),
        (
            "whatis none; echo $status",
            "file does not exist\n",
            "rc: whatis: none: file does not exist\n",
            "",
        ),
        (
            "whatis none cd",
            "builtin cd\n",
            "rc: whatis: none: file does not exist\n",
            "file does not exist",
        ),
        (
            "whatis /bin/echo /bin/none",
            "/bin/echo\n",
            "rc: whatis: /bin/none: file does not exist\n",
            "file does not exist",
        ),
        ("whatis '*' ~ .", "'*'=(one two)\nbuiltin ~\nbuiltin .\n", "", ""),
        ("whatis", "", "", ""),
        (
            "whatis cd >[1=]; echo $status",
            "bad file descriptor\n",
            "rc: whatis: bad file descriptor\n",
            "",
        ),
    ]);
}

#[test]
fn background_commands_are_waited_for() {
    check(&[
        ("echo a &", "a\n", "", ""),
        ("false; true &\necho $status", "false\n", "", ""),
        ("exit a &\necho $apid; wait $apid; echo $status", "2\na\n", "", ""),
        (
            "exit a &\nx=$apid\nexit b &\ntrue; wait $apid; echo $status; wait $x; echo $status",
            "b\na\n",
            "",
            "",
        ),
        ("exit a &\nwait; args $status", "<>\n", "", ""),
        ("wait; args $status", "<>\n", "", ""),
        (
            "exit a &\nwait $apid; wait $apid; echo $status",
            "no such child\n",
            "rc: wait: no such child\n",
            "",
        ),
        ("wait 99", "", "rc: wait: no such child\n", "no such child"),
        ("wait x", "", "rc: wait: no such child\n", "no such child"),
        ("exit a &\necho b | cat; wait $apid; echo $status", "b\na\n", "", ""),
        ("exit a &\nx=`{echo b}; wait $apid; echo $status $x", "a b\n", "", ""),
        ("cat &\nwait; cat", "input\nmore\n", "", ""),
        ("cat <two &", "one\ntwo\n", "", ""),
        ("echo a | cat &\nwait $apid; echo $status", "a\n\n", "", ""),
        ("{echo a; exit b} &\nwait $apid; echo $status", "a\nb\n", "", ""),
        (
            "exit a &\n@ {wait $apid}; echo $status",
            "no such child\n",
            "rc: wait: no such child\n",
            "",
        ),
        ("fds >x &\nwait; cat x", "0 1 2\n", "", ""),
    ]);
}

#[test]
fn notes_end_or_call() {
    check(&[
        ("note interrupt; echo no", "", "", "interrupt"),
        ("fn sigint {echo int $*}; note interrupt; echo go on", "int sigint\ngo on\n", "", ""),
        ("fn sigint {echo int}; fn sigint; note interrupt; echo no", "", "", "interrupt"),
        ("fn sighup {echo hup}; note hangup; note alarm; echo no", "hup\n", "", "alarm"),
        ("fn sigalrm {echo alarm}; note alarm; echo a", "alarm\na\n", "", ""),
        ("fn sigfpe {echo fpe}; note 'sys: fp: division'; echo a", "fpe\na\n", "", ""),
        ("fn sigint {exit x}; note interrupt; echo no", "", "", "x"),
        ("fn sigexit {echo bye}; note interrupt; echo no", "bye\n", "", "interrupt"),
        ("fn sigint {false}; note interrupt; args $status", "<>\n", "", ""),
        ("fn sigint {echo int}; note interrupt >x; cat x; echo a", "int\na\n", "", ""),
        ("fn sigint {echo int}; note interrupt", "int\n", "", ""),
        ("fn sigint {echo int}; x=`{note interrupt; echo a}; echo $x", "int a\n", "", ""),
        ("fn sigint {echo int}; {note interrupt; echo a} >x; echo b; cat x", "b\nint\na\n", "", ""),
        ("note other; echo no", "", "", "other"),
        ("x=`{note interrupt}; echo no", "", "", "interrupt"),
        ("while() note interrupt", "", "", "interrupt"),
        ("{note interrupt; echo no} >x; echo no", "", "", "interrupt"),
    ]);
}

#[test]
fn flags_change_what_is_done() {
    check_flags(
        &["-e"],
        &[
            ("false; echo no", "", "", "false"),
            ("true; echo a", "a\n", "", ""),
            ("if(false) echo a; echo b", "b\n", "", ""),
            ("while(false) echo a; echo b", "b\n", "", ""),
            ("false && echo a; echo b", "b\n", "", ""),
            ("true && false; echo no", "", "", "false"),
            ("false || false; echo no", "", "", "false"),
            ("false || echo a; ! true; echo b", "a\nb\n", "", ""),
            ("! false; echo a", "a\n", "", ""),
            ("true | false; echo no", "", "", "|false"),
            ("{false; echo no}; echo no", "", "", "false"),
            ("fn f {false; echo no}; f; echo no", "", "", "false"),
            ("fn f {false; echo in}; if(f) echo a", "in\na\n", "", ""),
            ("@ {false; echo no}; echo no", "", "", "false"),
            ("~ a b; echo no", "", "", "no match"),
            ("none; echo no", "", "rc: none: file does not exist\n", "file does not exist"),
            (
                "echo a >none/x; echo no",
                "",
                "rc: none/x: file does not exist\n",
                "file does not exist",
            ),
            ("for(i in a b) {echo $i; false}", "a\n", "", "false"),
            ("false &\nwait; echo a", "a\n", "", ""),
            ("x=`{false}; echo no", "", "", "false"),
            ("eval false; echo no", "", "", "false"),
        ],
    );
    check_flags(
        &["-x"],
        &[
            ("echo a 'b c' $1", "a b c one\n", "echo a 'b c' one\n", ""),
            ("x=(a b) echo $x", "a b\n", "x=(a b)\necho a b\n", ""),
            ("x='*'", "", "x='*'\n", ""),
            ("for(i in 1 2) true $i", "", "true 1\ntrue 2\n", ""),
            ("~ a [ab]; cd d >x", "", "~ a '[ab]'\ncd d\n", ""),
            (
                "echo a >x; 'if' b",
                "",
                "echo a\n'if' b\nrc: if: file does not exist\n",
                "file does not exist",
            ),
            ("fn f {echo b}; f a | cat", "b\n", "f a\necho b\ncat\n", ""),
        ],
    );
    check_flags(
        &["-s"],
        &[("false; true; if(false) true; /bin/exit 'a b'", "", "false\na b\n", "a b")],
    );
    check_flags(
        &["-v"],
        &[("echo a\nfn f {\necho b }; f\n\n", "a\nb\n", "echo a\nfn f {\necho b }; f\n\n", "")],
    );
    check_flags(&["-pdrV", "-mx", "-Im", "y"], &[("echo $*", "one two\n", "", "")]);
}

#[test]
fn arguments_choose_the_input() {
    const USAGE: &str = "usage: rc [-srdiIlxepvV] [-c command] [-m initial] [file [arg ...]]\n";
    let rows: InputRows = &[
        (&["script", "a", "-b"], &[], ("script a -b\n", "", "false")),
        (&["--", "script"], &[], ("script\n", "", "false")),
        (&["none"], &[], ("", "rc: none: file does not exist\n", "file does not exist")),
        (&["wrong"], &[], ("before\n", "rc: line 2: unexpected )\n", "line 2: unexpected )")),
        (&["-z"], &[], ("", USAGE, "usage")),
        (&["-c"], &[], ("", USAGE, "usage")),
        (&["-ec", "false; echo no"], &[], ("", "", "false")),
        (&["-cecho a"], &[], ("a\n", "", "")),
        (&[], &["echo a\necho b\n"], ("a\nb\n", "", "")),
        (&[], &["echo a; ec", "ho b\nfalse"], ("a\nb\n", "", "false")),
        (&[], &["{\necho a\n", "echo b\n", "}\n"], ("a\nb\n", "", "")),
        (&[], &["cat\n", "a\n", "b\n"], ("a\nb\n", "", "")),
        (
            &[],
            &["echo a\n\necho )\necho b\n"],
            ("a\n", "rc: line 3: unexpected )\n", "line 3: unexpected )"),
        ),
        (&[], &["cat <<E\n", "a\n", "E\necho b\n"], ("a\nb\n", "", "")),
        (
            &[],
            &["{echo a"],
            ("", "rc: line 1: unexpected end of input\n", "line 1: unexpected end of input"),
        ),
        (&["-i"], &["echo a\n"], ("a\n", "% % ", "")),
        (&["-i"], &["{\n", "echo a\n", "}\n"], ("a\n", "%   % ", "")),
        (
            &["-i"],
            &["echo )\n", "echo $status\n"],
            ("line 1: unexpected )\n", "% rc: line 1: unexpected )\n% % ", ""),
        ),
        (&["-i"], &["echo )\necho a\n"], ("a\n", "% rc: line 1: unexpected )\n% ", "")),
        (&["-i"], &["prompt=(a b)\n", "{\n", "}\n"], ("", "% aba", "")),
        (&["-i"], &["prompt=()\n", "{\n", "}\n"], ("", "% ", "")),
        (&["-i"], &["{\n", "^interrupt", "echo a\n"], ("a\n", "%  \n% % ", "")),
        (&["-i"], &["{\n", "^interrupt\necho a\n"], ("a\n", "%  \n% ", "")),
        (&["-i"], &["^interrupt", "^interrupt", "echo a\n"], ("a\n", "% \n% \n% % ", "")),
        (&["-i"], &["x=1; note interrupt; echo no\n", "echo $x\n"], ("1\n", "% \n% % ", "")),
        (
            &["-i"],
            &["{x=2 {note interrupt; echo no}} >f\n", "args $x $status\n"],
            ("<interrupt>\n", "% \n% % ", ""),
        ),
        (
            &["-i"],
            &["fn sigint {echo int}\n", "^interrupt", "echo a\n"],
            ("int\na\n", "% % % ", ""),
        ),
        (&["-i"], &["^hangup", "echo a\n"], ("", "% ", "hangup")),
        (
            &["-i"],
            &["fn f {f}; f\n", "echo a\n"],
            ("a\n", "% rc: commands nested too deeply\n% % ", ""),
        ),
        (&["-i"], &["if(false) echo a\n", "if not echo b\n"], ("b\n", "% % % ", "")),
        (&["-ie"], &["false\n", "echo a\n"], ("", "% ", "false")),
        (&["-iI"], &["echo a\n"], ("a\n", "", "")),
        (&["-lc", "echo a"], &[], ("profile\na\n", "", "")),
    ];
    let mut wrong = String::new();
    for (arguments, input, expected) in rows {
        let mut fake = Fake::new(input);
        fake.process.environment.insert(b"home".to_vec(), b"/".to_vec());
        let found = outcome(&mut fake, arguments);
        if (&*found.0, &*found.1, &*found.2) != *expected {
            wrong += &format!("{arguments:?} {input:?}: {found:?}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// A shell that reads its commands from the console prompts, and takes the keys for each
/// prompt and after each program.  `-i` has any other prompt, but not take the keys, and
/// `-I` has none do so.
#[test]
fn a_shell_on_the_console_is_interactive() {
    for (arguments, is_on_console, prompts) in [
        (&[][..], true, 3),
        (&[], false, 0),
        (&["-i"], false, 3),
        (&["-I"], true, 0),
        (&["-c", "true"], true, 0),
        (&["script"], true, 0),
    ] {
        let mut fake = Fake::new(&["true\n", "true\n"]);
        fake.is_on_console = is_on_console;
        let (_, errors, _) = outcome(&mut fake, arguments);
        let claims = if is_on_console { prompts + prompts.max(1) - 1 } else { 0 };
        assert_eq!((fake.claims, errors), (claims, "% ".repeat(prompts)), "{arguments:?}");
    }
    for (arguments, claims) in [(&["-l"][..], 2), (&["-lc", "true"], 0)] {
        let mut fake = Fake::new(&[]);
        fake.is_on_console = true;
        fake.files.insert("/rc/lib/profile".to_string(), ("x=1".into(), false));
        outcome(&mut fake, arguments);
        assert_eq!(fake.claims, claims, "{arguments:?}");
    }
}

/// An interrupt that comes during a foreground command does not end the wait for it.
#[test]
fn an_interrupted_command_is_waited_for() {
    for script in ["note interrupt\n", "@ note interrupt\n", "note interrupt | cat\n"] {
        let mut fake = Fake::new(&[script]);
        outcome(&mut fake, &["-i"]);
        assert!(fake.process.ended.is_empty(), "{script}");
    }
}

/// A second interrupt gives up the wait for a foreground command, which goes on as one in
/// the background.  One does not.
#[test]
fn a_second_interrupt_leaves_a_command_behind() {
    for (line, interrupts, output, error) in [
        ("/bin/exit a; echo no\n", 1, "no such child\n", "rc: wait: no such child\n"),
        ("/bin/exit a; echo no\n", 2, "a\n", ""),
        ("@ exit a; echo no\n", 2, "a\n", ""),
        ("exit a | exit b; echo no\n", 2, "a\n", ""),
    ] {
        let mut fake = Fake::new(&[line, "wait 2; echo $status\n"]);
        fake.interrupts = interrupts;
        let found = outcome(&mut fake, &["-i"]);
        let errors = format!("% \n% {error}% ");
        assert_eq!(found, (output.into(), errors, "".into()), "{line}");
    }
}

/// An interrupt that comes just before a command starts gives up the line, or runs its function
/// once the command is over.
#[test]
fn an_early_interrupt_is_not_lost() {
    for (line, output, errors) in [
        ("echo no; echo no\n", "a\n", "% \n% % "),
        ("echo no | cat\n", "a\n", "% \n% % "),
        ("x=`{echo no}; echo no\n", "a\n", "% \n% % "),
        ("echo no &\n", "a\n", "% \n% % "),
        ("fn sigint {echo f}; echo b\n", "b\nf\na\n", "% % % "),
    ] {
        let mut fake = Fake::new(&[line, "echo a\n"]);
        fake.start_interrupts = 1;
        let found = outcome(&mut fake, &["-i"]);
        assert_eq!(found, (output.into(), errors.into(), "".into()), "{line}");
    }
}

/// The shell sees a note that came after its last command before it reads a line.
#[test]
fn a_note_before_a_read_loses_no_line() {
    let mut fake = Fake::new(&["echo a\n"]);
    fake.notes.push_back(b"interrupt".to_vec());
    let found = outcome(&mut fake, &["-i"]);
    assert_eq!(found, ("a\n".into(), "% \n% % ".into(), "".into()));
}

/// A shell in a window with the label `shell`, that reads `input` from the console.
fn in_window(input: &[&str]) -> Fake {
    let mut fake = Fake::new(input);
    fake.is_on_console = true;
    fake.files.insert(WINDOW.to_string(), (b"shell\n".to_vec(), false));
    let names = ["/bin/tool", "/bin/a\tb\u{7f}c", "/tmp/cat"].map(str::to_string);
    let long = format!("/bin/{}", "\u{e9}".repeat(40));
    for name in names.into_iter().chain([long]) {
        fake.files.insert(name, (Vec::new(), true));
    }
    fake
}

fn window_label(fake: &Fake) -> String {
    String::from_utf8_lossy(&fake.files[WINDOW].0).trim_end().to_string()
}

/// Rows of a line, what the programs in it saw as the label, and the label after it.
#[test]
fn the_window_names_the_program_that_the_shell_waits_for() {
    for (line, seen, after) in [
        ("cat /dev/label", "cat\n", "shell"),
        ("/bin/cat /dev/label; ./cat; cat /dev/label", "cat\ncat\n", "shell"),
        ("fn f {cat /dev/label}; f", "cat\n", "shell"),
        ("for(i in 1 2) cat /dev/label", "cat\ncat\n", "shell"),
        ("if(cat /dev/label) x=1", "cat\n", "shell"),
        ("x=cat; $x /dev/label", "cat\n", "shell"),
        ("builtin cat /dev/label", "cat\n", "shell"),
        ("cat </dev/label", "cat\n", "shell"),
        ("cat /dev/label | cat", "cat\n", "shell"),
        ("cat /dev/label | tool | line", "\n", "shell"),
        ("tool | cat /dev/label | tool", "", "shell"),
        ("cat /dev/label >/tmp/x | tool; cat /tmp/x", "tool\n", "shell"),
        ("cat /dev/label >/tmp/x | {tool}; cat /tmp/x", "tool\n", "shell"),
        ("tool | cat /dev/label >/tmp/x | tool; cat /tmp/x", "tool\n", "shell"),
        ("cat /dev/label >/tmp/x | cd; cat /tmp/x", "cat\n", "shell"),
        ("fn f {tool}; cat /dev/label >/tmp/x | f; cat /tmp/x", "cat\n", "shell"),
        ("cat /dev/label >/tmp/x | ~ a a; cat /tmp/x", "cat\n", "shell"),
        ("cat /dev/label >/tmp/x | $path(1); cat /tmp/x", "cat\n", "shell"),
        ("{cat /dev/label; tool} | {x=1; line}", "shell\n", "shell"),
        ("@ cat /dev/label", "cat\n", "shell"),
        ("@ {cat /dev/label}", "cat\n", "shell"),
        ("@ {x=1; cat /dev/label}", "shell\n", "shell"),
        ("x=`{cat /dev/label}; echo $x", "shell\n", "shell"),
        ("cat /dev/label &; wait", "shell\n", "shell"),
        ("eval cat /dev/label; . script", "cat\nscript\n", "shell"),
        ("nosuch; cd /; whatis x; exit", "", "shell"),
        ("false || exit no", "", "shell"),
    ] {
        let mut fake = in_window(&[&format!("{line}\n")]);
        let (output, ..) = outcome(&mut fake, &[]);
        assert_eq!((&*output, &*window_label(&fake)), (seen, after), "{line}");
        assert!(!fake.process.descriptors.contains_key(&3), "{line} leaves a file open");
    }
}

/// A label that the program or somebody else sets while it runs is the shell's from then on.
#[test]
fn a_label_that_somebody_sets_stays() {
    let mut fake = in_window(&["echo mine >/dev/label\n", "cat /dev/label\n", "tool\n"]);
    assert_eq!(outcome(&mut fake, &[]).0, "cat\n");
    assert_eq!(window_label(&fake), "mine");
}

/// Names that a window would refuse are cut and mended, and one with nothing in it is none.
#[test]
fn a_label_is_one_that_a_window_takes() {
    let long = "\u{e9}".repeat(40);
    let cut = "\u{e9}".repeat(32);
    for (name, label) in [("'a\tb\u{7f}c'", "a?b?c"), (&*long, &*cut), ("/bin/", "shell")] {
        let mut fake = in_window(&[&format!("exec {name}\n")]);
        fake.files.insert("/bin/".to_string(), (Vec::new(), true));
        outcome(&mut fake, &[]);
        assert_eq!(window_label(&fake), label, "{name}");
        let mut fake = in_window(&[&format!("cat /dev/label >/tmp/x | {name}\ncat /tmp/x\n")]);
        assert_eq!(outcome(&mut fake, &[]).0, format!("{label}\n"), "{name}");
        assert_eq!(window_label(&fake), "shell", "{name}");
    }
}

/// `exec` leaves the name of the program, and with nothing to become, or none found, the
/// label stays.
#[test]
fn a_shell_that_becomes_a_program_names_it() {
    for (line, label) in [
        ("exec tool", "tool"),
        ("exec >/tmp/x", "shell"),
        ("exec nosuch", "shell"),
        ("exec bad", "shell"),
    ] {
        let mut fake = in_window(&[&format!("{line}\n")]);
        outcome(&mut fake, &[]);
        assert_eq!(window_label(&fake), label, "{line}");
    }
}

/// An interrupt ends neither the setting of the label nor its return, whatever call it comes
/// in, also when a second one gives up the wait.
#[test]
fn an_interrupt_leaves_the_label_of_the_shell() {
    for line in ["note interrupt\n", "@ note interrupt\n", "tool | note interrupt\n"] {
        for interrupts in 0..3 {
            for window_interrupts in 0..8 {
                let mut fake = in_window(&[line, "cat /dev/label\n"]);
                (fake.interrupts, fake.window_interrupts) = (interrupts, window_interrupts);
                let (output, ..) = outcome(&mut fake, &[]);
                assert_eq!(window_label(&fake), "shell", "{line} {interrupts}");
                assert_eq!(output, "cat\n", "{line} {interrupts} {window_interrupts}");
            }
        }
    }
}

/// The label is the shell's again when the program could not be started, be it for an interrupt
/// or for want of a process.
#[test]
fn a_program_that_does_not_start_leaves_no_label() {
    for line in ["tool\n", "@ tool\n", "cat | tool\n"] {
        let mut fake = in_window(&[line, "cat /dev/label\n"]);
        fake.start_interrupts = 1;
        assert_eq!(outcome(&mut fake, &[]), ("cat\n".into(), "% \n% % ".into(), "".into()));
        assert_eq!(window_label(&fake), "shell", "{line}");
        let mut fake = in_window(&[line]);
        fake.children_left = 0;
        outcome(&mut fake, &[]);
        assert_eq!(window_label(&fake), "shell", "{line}");
    }
}

/// A shell inside another gives back the name that the other gave it, and only a shell that has
/// the console's keys touches the label.
#[test]
fn a_shell_in_a_shell_has_its_own_name() {
    let mut fake = in_window(&["rc\n", "cat /dev/label\n", "tool\n"]);
    assert_eq!(outcome(&mut fake, &[]).0, "cat\n");
    assert_eq!(window_label(&fake), "shell");
    let mut fake = in_window(&["rc -c 'cat /dev/label; tool'\n"]);
    assert_eq!(outcome(&mut fake, &[]).0, "rc\n");
    for (arguments, is_on_console) in
        [(&["-c", "cat /dev/label"][..], true), (&["-I"], true), (&["-i"], false)]
    {
        let mut fake = in_window(&["cat /dev/label\n"]);
        fake.is_on_console = is_on_console;
        assert_eq!(outcome(&mut fake, arguments).0, "shell\n", "{arguments:?}");
    }
}

/// Where there is no window nothing is made or said.
#[test]
fn a_shell_in_no_window_makes_no_label() {
    let mut fake = Fake::new(&["echo a | cat\n", "exec true\n"]);
    fake.is_on_console = true;
    let found = outcome(&mut fake, &[]);
    assert_eq!(found, ("a\n".into(), "% % ".into(), "".into()));
    assert!(!fake.files.contains_key(WINDOW));
}

#[test]
fn an_interrupt_just_before_a_program_starts_isnt_lost() {
    for (input, expected, started) in [
        ("true; echo no\n", "next\n", 1),
        ("fn sigint {echo int}; true; echo on\n", "int\non\nnext\n", 4),
    ] {
        for is_at_start in [false, true] {
            let mut fake = Fake::new(&[input, "echo next\n"]);
            fake.is_interrupted_early = !is_at_start;
            fake.start_interrupts = is_at_start.into();
            let first = fake.last_pid;
            let (output, _, _) = outcome(&mut fake, &["-i"]);
            let found = (output.as_str(), fake.last_pid - first);
            assert_eq!(found, (expected, started), "{input} {is_at_start}");
        }
    }
}

#[test]
fn a_shell_named_with_a_dash_is_a_login() {
    let mut fake = Fake::new(&["echo a\n"]);
    fake.process.environment.insert(b"home".to_vec(), b"/".to_vec());
    assert_eq!(run(&mut fake, b"-rc", &[]), b"");
    assert_eq!(fake.output.borrow_mut().make_contiguous(), b"profile\na\n");
}

/// Rows of whether there is a profile in the home directory and one for everybody, what is
/// the first there, and what a login prints, reports and ends with.
#[test]
fn a_login_reads_one_profile_and_goes_on() {
    let rows = [
        (Some("echo own"), Some("echo all"), ("own\na\n", "% % ", "")),
        (None, Some("echo all"), ("all\na\n", "% % ", "")),
        (Some("echo own"), None, ("own\na\n", "% % ", "")),
        (None, None, ("a\n", "% % ", "")),
        (None, Some("prompt=('> ' .)\nfn f {echo f}"), ("a\n", "> > ", "")),
        (None, Some("echo b\necho )\necho c"), ("b\na\n", "rc: line 2: unexpected )\n% % ", "")),
        (
            None,
            Some("cd /none; echo c"),
            ("c\na\n", "rc: cd: /none: file does not exist\n% % ", ""),
        ),
        (None, Some("false"), ("a\n", "% % ", "")),
        (None, Some("exit all"), ("", "", "all")),
    ];
    for (own, all, expected) in rows {
        let mut fake = Fake::new(&["echo a\n"]);
        fake.process.environment.insert(b"home".to_vec(), b"/".to_vec());
        fake.files.remove("/lib/profile");
        for (path, text) in [("/lib/profile", own), ("/rc/lib/profile", all)] {
            if let Some(text) = text {
                fake.files.insert(path.to_string(), (text.into(), false));
            }
        }
        let found = outcome(&mut fake, &["-il"]);
        assert_eq!((&*found.0, &*found.1, &*found.2), expected, "{own:?} {all:?}");
    }
    let mut fake = Fake::new(&[]);
    fake.files.insert("/rc/lib/profile".to_string(), ("echo all".into(), false));
    assert_eq!(outcome(&mut fake, &["-l"]).0, "all\n", "without a home");
    let mut fake = Fake::new(&["echo a\n"]);
    fake.files.insert("/rc/lib/profile".to_string(), ("echo all".into(), false));
    assert_eq!(outcome(&mut fake, &["-i"]).0, "a\n", "without -l");
}

/// Rows of a script and the environment after it, as `env` prints it.
#[test]
fn the_environment_is_kept() {
    let long = "a".repeat(300);
    let rows = [
        ("", ""),
        ("x=a", "x=a\n"),
        ("x=(a 'b c' '')", "x=a\\x01b c\\x01\n"),
        ("x=''", "x=\n"),
        ("x=a; x=()", ""),
        ("x=a; x=b true", "x=a\n"),
        ("x=b true", ""),
        ("x=b {x=c}", ""),
        ("for(i in a b) true", "i=b\n"),
        ("path=(/bin .)", "path=/bin\\x01.\n"),
        ("*=(a b); status=x; pid=1; apid=2; true &\n", ""),
        ("fn f {echo a}", "fn#f=fn f {\\n\\techo a\\n}\\n\n"),
        ("fn f {echo a}; fn f", ""),
        ("@ {x=a}; x=b | y=c; `{z=d}", ""),
        (&format!("x=a; x={long}"), ""),
        (&format!("fn f {{true}}; fn f {{{long}}}"), ""),
    ];
    for (script, expected) in rows {
        let mut fake = Fake::new(&[]);
        outcome(&mut fake, &["-c", script]);
        fake.output.borrow_mut().clear();
        fake.program("env", &[]).unwrap();
        let found = String::from_utf8(fake.output.borrow().iter().copied().collect()).unwrap();
        assert_eq!(found, expected, "{script}");
    }
    check(&[
        ("x=a env", "x=a\n", "", ""),
        ("x=(a b); fn f {echo f $x}; rc -c 'f; x=c; f'; echo $x", "f a b\nf c\na b\n", "", ""),
        (
            "path=/other rc -c 'echo $path; echo'",
            "",
            "rc: rc: file does not exist\n",
            "file does not exist",
        ),
        ("status=x *=y rc -c 'args $status $* $pid'", "<><2>\n", "", ""),
        ("fn f {cat <<E\n$1\nE\n}; rc -c 'f a'", "a\n", "", ""),
        ("a/b=1; echo $'a/b' $status", "1 \n", "rc: a/b: bad variable name\n", ""),
        (
            &format!("x={long}; y=$x; args $#y"),
            "<1>\n",
            "rc: x: value too long\nrc: y: value too long\n",
            "",
        ),
    ]);
}

#[test]
fn a_bad_environment_is_no_obstacle() {
    for (flags, errors) in [("-c", ""), ("-vc", "rc: fn#g: not a function\n")] {
        let mut fake = Fake::new(&[]);
        for (name, value) in [("fn#g", "echo )"), ("fn#h", "fn i {}"), ("fn#k", "fn k {echo k}")] {
            fake.process.environment.insert(name.into(), value.into());
        }
        let (output, found, status) = outcome(&mut fake, &[flags, "k; g"]);
        assert_eq!((&*output, &*status), ("k\n", "file does not exist"));
        assert!(found.contains(errors), "{found}");
        assert_eq!(found.matches("not a function").count(), if errors.is_empty() { 0 } else { 2 });
    }
}

/// With every number of children, all that can't be started is an error and no more.
#[test]
fn a_child_that_cannot_start_is_an_error() {
    let script = "echo a | cat; x=`{echo b}; cat <{echo c}; cat <<E; @ true; true &\nd\nE\nwait";
    for children in 0..9 {
        let mut fake = Fake::new(&[]);
        fake.children_left = children;
        let (_, errors, _) = outcome(&mut fake, &["-c", script]);
        assert!(errors.contains("no processes"), "{children}");
        let open: Vec<_> = fake.process.descriptors.keys().copied().collect();
        assert_eq!(open, [0, 1, 2], "{children}");
    }
}

/// The text of a function in the environment is what its definition prints.
#[test]
fn a_here_document_in_a_function_is_exported() {
    let document = HereDocument { marker: b"E".to_vec(), is_quoted: false, body: b"$x\n".to_vec() };
    let command = Command::Simple(crate::Simple {
        words: vec![crate::Word::Literal(crate::Literal::quoted("cat"))],
        redirections: vec![crate::Redirection::Here { descriptor: 0, document }],
        ..crate::Simple::default()
    });
    let body = List { items: vec![crate::Item { command, is_background: false }] };
    let mut fake = Fake::new(&[]);
    let mut state = State::default();
    let mut shell = Shell { machine: &mut fake, state: &mut state };
    shell.set_function(b"f", Some(Rc::new(body.clone())));
    let entry = &fake.process.environment[&b"fn#f"[..]];
    let function = Command::Function { names: vec![b"f".to_vec()], body: Rc::new(body) };
    let list = List { items: vec![crate::Item { command: function, is_background: false }] };
    assert_eq!(*entry, print(&list));
}

/// A shell with `$history`, that reads `input`.
fn with_history(input: &[&str], path: &str) -> Fake {
    let mut fake = Fake::new(input);
    fake.process.environment.insert(b"history".to_vec(), path.into());
    fake
}

#[test]
fn an_interactive_shell_keeps_what_it_reads() {
    let kept = |fake: &Fake| fake.files.get("/tmp/h").map(|file| file.0.clone());
    let input = [
        "echo a;  echo b # c\n",
        "\n# nothing\n",
        "if(true){\n",
        "\techo 'x\ny'\n}\n",
        "cat <<E\nz\nE\n",
        "echo )\n",
        "exit e\n",
    ];
    let mut fake = with_history(&input, "/tmp/h");
    fake.files.insert("/tmp/h".to_string(), (b"old\n".to_vec(), false));
    let (output, _, status) = outcome(&mut fake, &["-i"]);
    assert_eq!((&*output, &*status), ("a\nb\nx\ny\nz\n", "e"));
    let expected = "old\necho a;  echo b # c\nif(true){\x01\techo 'x\x01y'\x01}\n\
                    cat <<E\x01z\x01E\nexit e\n";
    assert_eq!(String::from_utf8(kept(&fake).unwrap()).unwrap(), expected);
    assert!(!fake.process.descriptors.keys().any(|open| OWN.contains(open)));

    for arguments in [&["-I"][..], &["-ic", "true"], &["-i", "script"]] {
        let mut fake = with_history(&["true\n"], "/tmp/h");
        fake.files.insert("script".to_string(), (b"true\n".to_vec(), false));
        outcome(&mut fake, arguments);
        assert_eq!(kept(&fake), None, "{arguments:?}");
    }
}

/// The history changes no status, and one that can't be written is told of once.
#[test]
fn a_history_that_fails_is_given_up() {
    let input = ["false\n", "echo $status $#history\n", "echo $status $#history\n"];
    let mut fake = with_history(&input, "/tmp/h");
    let (output, errors, _) = outcome(&mut fake, &["-i"]);
    assert_eq!((&*output, &*errors), ("false 1\n 1\n", "% % % % "));
    let mut fake = with_history(&input, "/none/h");
    let (output, errors, _) = outcome(&mut fake, &["-i"]);
    let expected = "% rc: /none/h: file does not exist\n% % % ";
    assert_eq!((&*output, &*errors), ("false 0\n 0\n", expected));
}

/// A command is kept before it runs, each by itself, and by a shell that has any status.  An
/// interrupt keeps the history, and an error of a write gives it up as one of an open does.
#[test]
fn a_history_is_kept_command_by_command() {
    let seen = ["cat /tmp/h\ncat /tmp/h\n", "exit 'a b'\n"];
    let (output, _, status) = outcome(&mut with_history(&seen, "/tmp/h"), &["-i"]);
    assert_eq!(&*output, "cat /tmp/h\ncat /tmp/h\ncat /tmp/h\n");
    assert_eq!(&*status, "a b");
    let mut fake = with_history(&["echo a \r\n", " \t echo b \t\n"], "/tmp/h");
    outcome(&mut fake, &["-i"]);
    assert_eq!(fake.files["/tmp/h"].0, b"echo a \r\necho b\n");

    let too_long = format!("echo $status $#history #{}\n", "x".repeat(64));
    let mut fake = with_history(&["false\n", &too_long, &too_long], WINDOW);
    let (output, errors, _) = outcome(&mut fake, &["-i"]);
    assert_eq!((&*output, errors.matches("bad argument").count()), ("false 0\n 0\n", 1));

    let mut fake = with_history(&["echo $#history\n", "echo $#history\n"], WINDOW);
    fake.window_interrupts = 1;
    let descriptors = fake.process.descriptors.len();
    assert_eq!(outcome(&mut fake, &["-i"]).0, "1\n", "the second, as the first is given up");
    assert_eq!((fake.window_interrupts, fake.process.descriptors.len()), (0, descriptors));
}

/// `""` of the profile prints the command that `"` gives it, and runs it in the shell.
#[test]
fn a_command_is_done_again_in_the_shell() {
    let again = |found: &str, then: &str| {
        let mut fake = Fake::new(&[]);
        fake.files.insert("/tmp/found".to_string(), (found.into(), false));
        let text = [
            "fn '\"' {args $* >/tmp/asked; cat /tmp/found}\n",
            startup::PROFILE.split_once("if(~ $#home 1){").expect("the functions").0,
            then,
        ];
        let done = outcome(&mut fake, &["-c", &text.concat()]);
        (done, String::from_utf8_lossy(&fake.files["/tmp/asked"].0).into_owned())
    };
    let (done, asked) = again("x=(1 2)\necho 'a  b'\n", "\"\" ec ho; echo $#x $#ifs");
    assert_eq!(done, ("a  b\n2 1\n".into(), "-n x=(1 2)\necho 'a  b'\n\n".into(), "".into()));
    assert_eq!(asked, "<-1><ec><ho>\n");
    let (done, asked) = again("", "\"\"");
    assert_eq!(done, ("".into(), "".into(), "no such command".into()));
    assert_eq!(asked, "<-1>\n");
}
