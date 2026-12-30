//! The interpreter: it runs commands on a [`Machine`], which is the kernel for the
//! program and memory for the tests.
//!
//! # Status
//!
//! - A program's status is its wait message, which is empty for success.  A pipeline's
//!   is those of its commands with a `|` between them.  A status of nothing but `|` is
//!   true, and a process that ends with one ends with an empty one.
//! - `!` makes a true status `false`, and any other empty.  `~` gives `no match`.
//! - What fails before it runs prints `rc: what: error`, and its status is the error.
//! - A script goes on after a program that isn't found or can't be executed, and after a
//!   built-in that fails.  It ends, with the error as its status, when the shell can't do
//!   its own part: words that come to nothing sensible, a redirection, a pipe or a child
//!   that can't be made, an error of syntax, also in `eval` and `.`, an `if not` with no
//!   `if`, and commands nested too deeply.  An interactive shell then reads its next line.
//! - An assignment that the environment refuses is made, and changes no status.
//! - `if` and `while` whose condition is false at first, `for` over nothing, `switch`
//!   with no match, `{}` and `fn` have an empty one.  After `while` it is that of the
//!   last body.  In the body of `if not` it starts as that of the condition.
//! - A command that is only assignments has that of its last backquote, or an empty one.
//!   A command with `&` leaves it alone.
//!
//! # Processes
//!
//! - Built-ins, functions, blocks and what is made of them run in the shell.  The
//!   commands of a pipeline, `@`, backquotes, pipe names and `&` run in children, whose
//!   variables, functions and environment are copies.
//! - Children that ended and that nobody waits for are collected as others start, once
//!   there are 16.
//! - `<{...}` and `>{...}` are `/fd/n`, open until the command they are an argument of
//!   ends.  Nothing waits for their commands but `wait` with no argument.
//! - A here document is written to a pipe by a child of its own, so one longer than a
//!   pipe holds blocks nobody else.
//! - A command with `&` is in a note group of its own and reads `/dev/null`.
//! - A name with a `/` in it is a path.  Any other is a function, a built-in, or a file
//!   that can be executed in a directory of `$path`, in that order.
//!
//! # Descriptors
//!
//! Redirections are made in the shell, in order, and undone when the command ends, or at
//! once if there is none.  Those of `exec` with no program stay.
//! Commands may use the descriptors below 32; those above are the shell's, for what it
//! has put aside and for pipes.  Those of them that are open when the shell starts are
//! left alone, as they may be the `/fd/n` among its arguments.
//!
//! # Environment
//!
//! Each assignment writes the variable's entry, and `fn` that of `fn#name`.  A list or a
//! function that has no entry, as the machine refused it, stays in the shell, which
//! says so.  `*`, `status`, `pid` and `apid` have none, nor have `ifs`, `path` and
//! `prompt` until they are assigned.  An assignment before a command is undone in the
//! environment too, except that of `status`.
//!
//! # History
//!
//! An interactive shell adds each line of commands that it reads from standard input to the end of
//! the file `$history`, before it runs them, if that variable has a value.  It is one write of one
//! line, so that several shells can share a file that is only added to.  A newline in the commands
//! is the byte 1 there.  Lines without a command or with an error of syntax aren't added.  When the
//! file can't be written the shell says so and empties the variable.
//!
//! # Notes
//!
//! The shell looks for a note before each command, before it reads standard input, and
//! when `wait` is interrupted.  A foreground command gets the console's notes too, and the
//! shell waits until it ends, as it may handle them.  But a command can be in another note
//! group, as after `rfork`, or ignore an interrupt.  So when the same note comes again, and
//! has no function, the shell gives up the wait, and the command goes on as one with `&`
//! that `wait` finds.  A backquote is given up at the first interrupt, without a wait.  An
//! interrupt that a foreground program handles still ends the rest of the shell's line, as
//! in Plan 9.
//!
//! If there is a function `sigint`, `sighup`, `sigalrm` or `sigfpe` for a note, that runs when the command is over, with
//! the descriptors that the next one has, and the shell goes on.  Otherwise an interactive
//! shell gives up what it does for an `interrupt`, and any other ends with the note as its
//! status.  `sigexit` runs when the shell ends, but not when a child does.
//!
//! Four things are left as they are.  A note that comes between the last look and the
//! read of standard input is seen only after that read, whose line then runs, and one between
//! the last look and `wait` only when a child ends or another note comes.  A note with a
//! function that comes just before a program starts doesn't reach the program.  When two
//! notes with no function come at once the second ends `sigexit`.  The shell remembers each
//! command with `&` until a `wait` asks for it, so a loop that makes them without end grows.
//!
//! # The window
//!
//! While an interactive shell on a console waits for a program, `/dev/label`, if there is one,
//! has the program's name, so that the title of its window says what runs there.
//!
//! - The name is the last part of the path that the program was called by, up to 64 bytes, with
//!   `?` for what can't be printed.  A script is known by its own name.
//! - A pipeline, or what comes after `@`, has the name of its last program, out of those whose
//!   names are written out.
//! - Built-ins, functions, backquotes and commands with `&` have none, but the programs that a
//!   function runs in the shell do.
//! - After the program the label is what it was before, also when a note ended the wait.  One that
//!   the program or somebody else has set meanwhile stays.
//! - `exec` leaves the name of the program that the shell becomes.
//!
//! # Built-ins
//!
//! | command | what it does |
//! |---|---|
//! | `. file ...` | runs a file, found through `$path`, with the rest as `$*` |
//! | `builtin command ...` | runs a command that no function hides |
//! | `cd [dir]` | goes to `dir`, looked for in `$cdpath` and then as it is, or to `$home`; prints where a `$cdpath` other than `.` led |
//! | `eval ...` | runs its arguments, joined with blanks |
//! | `exec ...` | becomes a program; with none, its redirections stay |
//! | `exit [status]` | ends the shell |
//! | `flag f [+-]` | sets or clears a flag, or tells whether it is set |
//! | `rfork [letters]` | what the machine makes of the letters, or of `ens` |
//! | `shift [n]` | drops the first of `$*`, or `n` of them |
//! | `wait [pid]` | waits for a command with `&`, or for every child |
//! | `whatis name ...` | prints what names are, as commands |
//!
//! `wait` with no argument does not return while a `>{...}` is open that is an argument of
//! the function it is in, as that command waits for the end of its input.
//!
//! `builtin ~` is `~`.  A `~` that isn't written as the first word, as in `$x`, takes its
//! patterns as they are, with nothing special in them.
//!
//! Every child has a copy of the environment anyway, so `rfork e` shows only to a process
//! that the shell shares its own with, such as the one that started it.
//!
//! # Flags
//!
//! `-c`, `-e`, `-i`, `-I`, `-l`, `-s`, `-v` and `-x` are the manual's; `-d`, `-m`, `-p`,
//! `-r` and `-V` do nothing.  `-e`, and `-s`, look at every simple command, pipeline and
//! `@`, outside of conditions, `!`, and what is left of `&&` and `||`.  `-x` prints a
//! command after its words are evaluated, without its redirections.  A shell with `-i` is
//! interactive, and so is one that reads its commands from the console without `-I`: it
//! prompts on descriptor 2, and goes on after an error of syntax.

mod builtin;
mod command;
mod label;
mod start;

#[cfg(test)]
mod tests;

use alloc::{collections::BTreeMap, format, rc::Rc, vec::Vec};

use crate::{Command, Directories, End, Error, List, Mode, World, encode, join, print_function};

pub use start::run;

/// What the interpreter needs of the system.  Paths, arguments and statuses are bytes,
/// and a machine that takes only text refuses others.
pub trait Machine: Directories {
    /// Open the file at `path`, on the lowest descriptor there is.  [`Mode::Write`] makes
    /// or empties it, and [`Mode::Append`] makes it or goes to its end.
    fn open(&mut self, path: &[u8], mode: Mode) -> Result<u32, Error>;

    /// Open the file at `path` to add to it, on the lowest descriptor there is.  One that isn't
    /// there is made for its owner only, and to be added to only if its server has that.
    fn open_private(&mut self, path: &[u8]) -> Result<u32, Error>;

    /// Make a pipe, and return the end to read and the end to write.
    fn pipe(&mut self) -> Result<(u32, u32), Error>;

    /// Make the descriptor `to` a copy of `from`.  What it was is closed.
    fn copy(&mut self, from: u32, to: u32) -> Result<(), Error>;

    fn close(&mut self, descriptor: u32) -> Result<(), Error>;

    /// Read once, and return the number of bytes, 0 at the end.
    fn read(&mut self, descriptor: u32, buffer: &mut [u8]) -> Result<usize, Error>;

    /// Write all of `bytes`.
    fn write(&mut self, descriptor: u32, bytes: &[u8]) -> Result<(), Error>;

    fn change_directory(&mut self, path: &[u8]) -> Result<(), Error>;

    /// Whether the file at `path` can be executed.
    fn is_program(&mut self, path: &[u8]) -> bool;

    /// Start a child that does [`run_job`] with copies of the descriptors, the
    /// environment and `state`, and ends with the status that returns.  Return its pid.
    /// Nothing waits for a [`Task::Write`], so it leaves no status.
    /// Fail with `interrupted` when a note came that [`Machine::take_note`] hasn't given yet:
    /// the child would not have it, and the shell would wait for the child.
    fn start(&mut self, state: &mut State, job: &Job) -> Result<u64, Error>;

    /// Become the program at `path`.  This returns only an error, or, on a machine that
    /// has run the program already, its status.
    fn exec(&mut self, path: &[u8], arguments: &[Vec<u8>]) -> Result<Vec<u8>, Error>;

    /// Whether this child has ended, so that a wait would not block.
    fn has_ended(&mut self, pid: u64) -> bool;

    /// Wait for any child to end.
    fn wait(&mut self) -> Result<Waited, Error>;

    /// Change what this process shares with others, as the letters of `rfork` say.
    fn rfork(&mut self, letters: &[u8]) -> Result<(), Error>;

    /// The entries of the environment.
    fn environment(&mut self) -> Result<Vec<Entry>, Error>;

    /// Write the entry `name` of the environment, or remove it if there is one.
    fn set_environment(&mut self, name: &[u8], value: Option<&[u8]>) -> Result<(), Error>;

    /// Have the notes that the console's keys make go to this shell's note group.
    fn claim_console(&mut self);

    /// Whether the open file `descriptor` is the console.
    fn is_console(&mut self, descriptor: u32) -> bool;

    /// A note that came since the last call.
    fn take_note(&mut self) -> Option<Vec<u8>>;

    /// The pid of this process.
    fn pid(&self) -> u64;
}

/// An entry of the environment: its name and its value.
pub type Entry = (Vec<u8>, Vec<u8>);

/// What became of a wait.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Waited {
    /// A child ended, with this pid and status.
    Ended(u64, Vec<u8>),
    /// There is no child.
    Nobody,
    /// A note came first.
    Interrupted,
}

/// What a child is to do.
#[derive(Clone, Debug)]
pub struct Job<'a> {
    pub task: Task<'a>,
    /// Descriptors to copy before anything else, each as from and to.
    pub copies: Vec<(u32, u32)>,
    /// The command ends in `&`: it reads `/dev/null` and is in a note group of its own.
    pub is_background: bool,
}

#[derive(Clone, Copy, Debug)]
pub enum Task<'a> {
    Command(&'a Command),
    List(&'a List),
    /// Become the program at `path`, which was called `name`.
    Program {
        name: &'a [u8],
        path: &'a [u8],
        arguments: &'a [Vec<u8>],
    },
    /// Write this to descriptor 1.
    Write(&'a [u8]),
}

/// All that a shell knows, which its children get a copy of.
#[derive(Clone, Debug, Default)]
pub struct State {
    variables: BTreeMap<Vec<u8>, Vec<Vec<u8>>>,
    functions: BTreeMap<Vec<u8>, Rc<List>>,
    /// The flags that are set, a bit for each letter.
    flags: u64,
    /// The result of the last command if it was an `if`, for `if not`.
    last_if: Condition,
    /// How many conditions this is in, where `-e` does nothing.
    conditions: usize,
    /// How many commands this is in.
    depth: usize,
    /// The descriptors that redirections changed, and where what they were is.
    saved: Vec<(u32, Option<u32>)>,
    /// The ends of pipes that no command is to see.
    pipes: Vec<u32>,
    /// The ends of pipes that commands know as `/fd/n`.
    names: Vec<u32>,
    /// How many of `names` are of the commands that the current one is in.
    outer_names: usize,
    /// The descriptors from [`OWN`] that were open when the shell started, a bit for each.
    inherited: u64,
    /// The children that no wait has returned.
    started: Vec<u64>,
    /// The children whose statuses somebody may want.
    children: Vec<Child>,
    /// The status of the last backquote of a command.
    output_status: Vec<u8>,
    /// The notes that came and that nothing was done about yet.
    notes: Vec<Vec<u8>>,
    is_interactive: bool,
    /// It reads its commands from the console, whose keys are for what it runs.
    has_keys: bool,
    is_child: bool,
}

#[derive(Clone, Debug)]
struct Child {
    pid: u64,
    /// The status, once it ended.
    status: Option<Vec<u8>>,
    /// It is a command with `&`, for `wait`.
    is_background: bool,
}

#[derive(Clone, Debug, Default)]
enum Condition {
    /// There was no `if`.
    #[default]
    Missing,
    True,
    /// It was false, with this status.
    False(Vec<u8>),
}

/// Why commands are given up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stop {
    /// The shell ends with `$status`.
    Exit,
    /// The process has been another program, and ends as that.
    Replaced,
    /// An interrupt has an interactive shell drop its input and read its next command.
    Interrupted,
    /// An error of the shell's own has an interactive one read its next command.
    Failed,
}

type Run<T = ()> = Result<T, Stop>;

/// The descriptors that the shell keeps for itself.
const OWN: core::ops::Range<u32> = 32..64;

/// The most commands that may run inside one another, which functions can do without end.
const MAX_RUNNING: usize = 200;

/// How many children there are before the shell collects those that ended each time it
/// starts one.
const MANY_CHILDREN: usize = 16;

/// Variables that are not in the environment.
const PRIVATE: [&[u8]; 4] = [b"*", b"status", b"pid", b"apid"];

/// Do what a child is for, and return its status.  This is for [`Machine::start`].
pub fn run_job(machine: &mut dyn Machine, state: &mut State, job: &Job) -> Vec<u8> {
    let mut shell = Shell { machine, state };
    match shell.become_child(job) {
        Ok(()) => {
            let _ = shell.task(job.task);
        }
        Err(error) => shell.fail(b"", &error),
    }
    shell.last_status()
}

struct Shell<'a> {
    machine: &'a mut dyn Machine,
    state: &'a mut State,
}

impl Shell<'_> {
    fn become_child(&mut self, job: &Job) -> Result<(), Error> {
        for &(from, to) in &job.copies {
            self.machine.copy(from, to)?;
        }
        self.close_own();
        let names = match job.task {
            Task::List(_) => self.state.outer_names,
            Task::Write(_) => 0,
            Task::Command(_) | Task::Program { .. } => self.state.names.len(),
        };
        for descriptor in self.state.names.split_off(names) {
            let _ = self.machine.close(descriptor);
        }
        if job.is_background {
            let null = self.machine.open(b"/dev/null", Mode::Read)?;
            if null != 0 {
                self.machine.copy(null, 0)?;
                self.machine.close(null)?;
            }
        }
        self.state.children.clear();
        self.state.started.clear();
        self.state.notes.clear();
        self.state.is_interactive = false;
        self.state.has_keys = false;
        self.state.is_child = true;
        Ok(())
    }

    fn task(&mut self, task: Task) -> Run {
        match task {
            Task::Command(command) => self.command(command, true),
            Task::List(list) => match &list.items[..] {
                [item] if !item.is_background => self.command(&item.command, true),
                _ => self.list(list),
            },
            Task::Program { name, path, arguments } => self.become_program(name, path, arguments),
            Task::Write(bytes) => {
                self.set_status(b"");
                if let Err(error) = self.machine.write(1, bytes) {
                    self.fail(b"here document", &error);
                }
                Ok(())
            }
        }
    }

    /// Become a program, or end with the error, as the shell's own descriptors are gone.
    fn become_program(&mut self, name: &[u8], path: &[u8], arguments: &[Vec<u8>]) -> Run {
        self.close_own();
        match self.machine.exec(path, arguments) {
            Ok(status) => {
                self.set_status(&status);
                Err(Stop::Replaced)
            }
            Err(error) => {
                self.fail(name, &error);
                Err(Stop::Exit)
            }
        }
    }

    /// Close what was put aside and the pipes that no command is to see.
    fn close_own(&mut self) {
        let saved = core::mem::take(&mut self.state.saved).into_iter().filter_map(|saved| saved.1);
        let pipes = core::mem::take(&mut self.state.pipes);
        for descriptor in saved.chain(pipes) {
            let _ = self.machine.close(descriptor);
        }
    }

    fn start(&mut self, task: Task, copies: &[(u32, u32)]) -> Result<u64, Error> {
        self.start_job(&Job { task, copies: copies.to_vec(), is_background: false })
    }

    /// Do `call` again as long as a note that has a function interrupts it.
    fn uninterrupted<T>(
        &mut self,
        mut call: impl FnMut(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        loop {
            match call(self) {
                Err(error) if error.message() == "interrupted" && !self.is_given_up() => {}
                result => return result,
            }
        }
    }

    fn start_job(&mut self, job: &Job) -> Result<u64, Error> {
        if self.state.started.len() >= MANY_CHILDREN {
            self.collect_ended();
        }
        let pid = self.uninterrupted(|shell| {
            if shell.is_given_up() {
                return Err(Error::new("interrupted"));
            }
            shell.machine.start(shell.state, job)
        })?;
        if !matches!(job.task, Task::Write(_)) {
            self.state.started.push(pid);
        }
        Ok(pid)
    }

    /// Wait for the children that ended, as each takes a place among the processes.
    fn collect_ended(&mut self) {
        let machine = &mut *self.machine;
        let count = self.state.started.iter().filter(|&&pid| machine.has_ended(pid)).count();
        for _ in 0..count {
            let Ok(Waited::Ended(pid, status)) = self.machine.wait() else { return };
            self.keep_status(pid, status);
        }
    }

    /// Print `rc: what: error`, and have the error be the status.  A call that a note
    /// interrupted is not worth a line.
    fn fail(&mut self, what: &[u8], error: &Error) {
        let text = format!("{error}");
        let separator: &[u8] = if what.is_empty() { b"" } else { b": " };
        let line = [b"rc: ", what, separator, text.as_bytes(), b"\n"].concat();
        if error.message() != "interrupted" {
            let _ = self.machine.write(2, &line);
        }
        self.set_status(text.as_bytes());
    }

    /// `result` if it is a value, or else [`Shell::fail`] with its error.
    fn check<T>(&mut self, what: &[u8], result: Result<T, Error>) -> Option<T> {
        result.map_err(|error| self.fail(what, &error)).ok()
    }

    /// `result` if it is a value.  Otherwise the shell can't do what it was told: it says
    /// so, and a script is over, as is the line of an interactive shell.
    fn require<T>(&mut self, what: &[u8], result: Result<T, Error>) -> Run<T> {
        result.map_err(|error| self.give_up(what, &error))
    }

    /// [`Shell::fail`], and end what [`Shell::require`] says.  A note that gives commands
    /// up comes first.
    fn give_up(&mut self, what: &[u8], error: &Error) -> Stop {
        self.fail(what, error);
        if self.is_given_up()
            && let Err(stop) = self.check_note()
        {
            return stop;
        }
        if self.state.is_interactive { Stop::Failed } else { Stop::Exit }
    }

    fn status(&self) -> Vec<u8> {
        join(self.variable(b"status")).unwrap_or_default()
    }

    fn set_status(&mut self, status: &[u8]) {
        self.set_private(b"status", Vec::from([status.to_vec()]));
    }

    /// The status that the process ends with.
    fn last_status(&self) -> Vec<u8> {
        if self.is_true() { Vec::new() } else { self.status() }
    }

    /// Whether the last command succeeded.
    fn is_true(&self) -> bool {
        self.variable(b"status").iter().flatten().all(|&byte| byte == b'|')
    }

    fn has_flag(&self, flag: u8) -> bool {
        flag_bit(flag).is_some_and(|bit| self.state.flags & bit != 0)
    }

    fn set_flag(&mut self, flag: u8, is_set: bool) {
        let bit = flag_bit(flag).unwrap_or(0);
        self.state.flags = if is_set { self.state.flags | bit } else { self.state.flags & !bit };
    }

    /// Set a variable that the environment is not told of.
    fn set_private(&mut self, name: &[u8], value: Vec<Vec<u8>>) {
        match self.state.variables.get_mut(name) {
            Some(old) => *old = value,
            None => {
                self.state.variables.insert(name.to_vec(), value);
            }
        }
    }

    /// Set a variable, or have it be one that was never assigned.
    fn restore(&mut self, name: &[u8], value: Option<Vec<Vec<u8>>>) {
        let is_assigned = value.is_some();
        self.set(name, value.unwrap_or_default());
        if !is_assigned {
            self.state.variables.remove(name);
        }
    }

    /// Set a variable, and say so if the environment doesn't take it.
    fn set(&mut self, name: &[u8], value: Vec<Vec<u8>>) {
        if !PRIVATE.contains(&name) {
            let entry = encode(&value);
            self.export(name, name, entry);
        }
        self.set_private(name, value);
    }

    fn set_function(&mut self, name: &[u8], body: Option<Rc<List>>) {
        let entry = Ok(body.as_ref().map(|body| print_function(name, body)));
        self.export(name, &[b"fn#", name].concat(), entry);
        match body {
            Some(body) => self.state.functions.insert(name.to_vec(), body),
            None => self.state.functions.remove(name),
        };
    }

    /// Write an entry of the environment.  One that is refused is removed, as it would
    /// be an old value.  This doesn't change the status.
    fn export(&mut self, name: &[u8], entry: &[u8], value: Result<Option<Vec<u8>>, Error>) {
        let done = value.and_then(|value| self.machine.set_environment(entry, value.as_deref()));
        if let Err(error) = done {
            let _ = self.machine.set_environment(entry, None);
            let status = self.status();
            self.fail(name, &error);
            self.set_status(&status);
        }
    }

    /// Copy a descriptor to one of the shell's own.
    fn own_copy(&mut self, from: u32) -> Result<u32, Error> {
        let own = self.free_own()?;
        self.machine.copy(from, own)?;
        Ok(own)
    }

    /// A descriptor of the shell's own that is not in use.
    pub(super) fn free_own(&self) -> Result<u32, Error> {
        let state = &*self.state;
        let is_used = |own: &u32| {
            state.inherited & (1 << own) != 0
                || state.saved.iter().any(|saved| saved.1 == Some(*own))
                || state.pipes.contains(own)
                || state.names.contains(own)
        };
        let own = OWN.rev().find(|own| !is_used(own));
        own.ok_or_else(|| Error::new("too many open files"))
    }

    /// Make a pipe of descriptors of the shell's own, and return the end to read and the
    /// end to write.
    fn pipe(&mut self) -> Result<(u32, u32), Error> {
        let (reader, writer) = self.machine.pipe()?;
        let result = self.own_pipe(reader, writer);
        let _ = self.machine.close(reader);
        let _ = self.machine.close(writer);
        result
    }

    fn own_pipe(&mut self, reader: u32, writer: u32) -> Result<(u32, u32), Error> {
        let own_reader = self.own_copy(reader)?;
        self.state.pipes.push(own_reader);
        match self.own_copy(writer) {
            Ok(own_writer) => {
                self.state.pipes.push(own_writer);
                Ok((own_reader, own_writer))
            }
            Err(error) => {
                self.close_pipe(own_reader);
                Err(error)
            }
        }
    }

    fn close_pipe(&mut self, end: u32) {
        self.state.pipes.retain(|&pipe| pipe != end);
        let _ = self.machine.close(end);
    }

    /// Take the notes that came, and say whether one of them was already waiting.
    fn take_notes(&mut self) -> bool {
        let mut is_repeated = false;
        while let Some(note) = self.machine.take_note() {
            if self.state.notes.contains(&note) {
                is_repeated = true;
            } else {
                self.state.notes.push(note);
            }
        }
        is_repeated
    }

    /// Take the notes that came, and say whether one ends what the shell does.  One with a
    /// function doesn't, and waits for [`Shell::check_note`].
    fn is_given_up(&mut self) -> bool {
        self.take_notes();
        let functions = &self.state.functions;
        self.state.notes.iter().any(|note| !functions.contains_key(note_function(note)))
    }

    /// Do what a note that came asks for.
    fn check_note(&mut self) -> Run {
        self.is_given_up();
        while !self.state.notes.is_empty() {
            let note = self.state.notes.remove(0);
            let name = note_function(&note);
            if let Some(body) = self.state.functions.get(name).cloned() {
                let status = self.status();
                self.call(&body, Vec::from([name.to_vec()]))?;
                self.set_status(&status);
                continue;
            }
            self.set_status(&note);
            let is_line = self.state.is_interactive && note == b"interrupt";
            return Err(if is_line { Stop::Interrupted } else { Stop::Exit });
        }
        Ok(())
    }

    /// Have a child's status kept until [`Shell::wait_for`] asks for it.
    fn expect(&mut self, pid: u64, is_background: bool) {
        self.state.children.push(Child { pid, status: None, is_background });
    }

    /// Wait for an expected child to end, and return its status.  One note gives up the
    /// wait if the child `is_background`.  Any other child gets the note too, and may
    /// handle it, so only the same note again gives up the wait for it.
    fn wait_for(&mut self, pid: u64, is_background: bool) -> Run<Vec<u8>> {
        loop {
            if let Some(status) = self.take_status(pid) {
                if !is_background {
                    self.claim_keys();
                }
                return Ok(status);
            }
            if !self.wait_for_any(is_background)? {
                self.state.children.retain(|child| child.pid != pid);
                return Ok(b"no such child".to_vec());
            }
        }
    }

    /// The status of a child that has ended, which is then forgotten.
    fn take_status(&mut self, pid: u64) -> Option<Vec<u8>> {
        let is_it = |child: &Child| child.pid == pid && child.status.is_some();
        let place = self.state.children.iter().position(is_it)?;
        self.state.children.remove(place).status
    }

    /// Have the console's keys be for this shell, if it reads the console: a program that
    /// it ran may have taken them.
    fn claim_keys(&mut self) {
        if self.state.has_keys {
            self.machine.claim_console();
        }
    }

    /// Wait until a child ends or a note comes, and do what the note asks for if this
    /// `can_give_up` or the same note was already waiting.  The foreground commands that
    /// are then given up go on in the background.  Return false if there was no child.
    fn wait_for_any(&mut self, can_give_up: bool) -> Run<bool> {
        match self.machine.wait() {
            Ok(Waited::Ended(pid, status)) => self.keep_status(pid, status),
            Ok(Waited::Interrupted) => {
                let is_repeated = self.take_notes();
                if self.is_given_up() && (can_give_up || is_repeated) {
                    for child in self.state.children.iter_mut().filter(|_| is_repeated) {
                        child.is_background |= child.status.is_none();
                    }
                    self.check_note()?;
                }
            }
            Ok(Waited::Nobody) => return Ok(false),
            Err(error) => {
                self.fail(b"wait", &error);
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Note that a child ended, and keep its status if it is expected.
    fn keep_status(&mut self, pid: u64, status: Vec<u8>) {
        self.state.started.retain(|&started| started != pid);
        if let Some(child) = self.state.children.iter_mut().find(|child| child.pid == pid) {
            child.status = Some(status);
        }
    }

    /// Run a list, whose status is empty if there is nothing in it.
    fn list_or_nothing(&mut self, list: &List) -> Run {
        if list.items.is_empty() {
            self.set_status(b"");
        }
        self.list(list)
    }

    /// The commands' output, with their status put aside.
    fn output_from(&mut self, reader: u32, pid: u64) -> Result<Vec<u8>, Error> {
        let mut output = Vec::new();
        let mut buffer = [0; 1024];
        loop {
            match self.machine.read(reader, &mut buffer) {
                Ok(0) => break,
                Ok(len) => {
                    output.try_reserve(len)?;
                    output.extend_from_slice(&buffer[..len]);
                }
                Err(error) if error.message() != "interrupted" || self.is_given_up() => {
                    return Err(error);
                }
                Err(_) => {}
            }
        }
        loop {
            match self.machine.wait()? {
                Waited::Ended(ended, status) if ended == pid => {
                    self.state.started.retain(|&started| started != pid);
                    self.state.output_status = status;
                    return Ok(output);
                }
                Waited::Ended(ended, status) => self.keep_status(ended, status),
                Waited::Nobody => return Ok(output),
                Waited::Interrupted if self.is_given_up() => {
                    return Err(Error::new("interrupted"));
                }
                Waited::Interrupted => {}
            }
        }
    }
}

/// The name of the function for a note, which is empty if it can have none.
fn note_function(note: &[u8]) -> &'static [u8] {
    match note {
        b"interrupt" => b"sigint",
        b"hangup" => b"sighup",
        b"alarm" => b"sigalrm",
        fault if fault.starts_with(b"sys: fp") => b"sigfpe",
        _ => b"",
    }
}

impl Directories for Shell<'_> {
    fn names(&mut self, directory: &[u8]) -> Result<Vec<Vec<u8>>, Error> {
        self.machine.names(directory)
    }

    fn exists(&mut self, path: &[u8]) -> Result<bool, Error> {
        self.machine.exists(path)
    }
}

impl World for Shell<'_> {
    fn variable(&self, name: &[u8]) -> &[Vec<u8>] {
        self.state.variables.get(name).map_or(&[], |value| value)
    }

    fn output(&mut self, commands: &List) -> Result<Vec<u8>, Error> {
        let (reader, writer) = self.pipe()?;
        let started = self.start(Task::List(commands), &[(writer, 1)]);
        self.close_pipe(writer);
        let output = started.and_then(|pid| self.output_from(reader, pid));
        self.close_pipe(reader);
        output
    }

    fn pipe_name(&mut self, end: End, commands: &List) -> Result<Vec<u8>, Error> {
        let (reader, writer) = self.pipe()?;
        let (theirs, ours, standard) = match end {
            End::Output => (writer, reader, 1),
            End::Input => (reader, writer, 0),
        };
        let started = self.start(Task::List(commands), &[(theirs, standard)]);
        self.close_pipe(theirs);
        if let Err(error) = started {
            self.close_pipe(ours);
            return Err(error);
        }
        self.state.pipes.retain(|&pipe| pipe != ours);
        self.state.names.push(ours);
        Ok(format!("/fd/{ours}").into_bytes())
    }
}

/// The bit of the flag with this letter.
fn flag_bit(flag: u8) -> Option<u64> {
    flag.is_ascii_alphabetic().then(|| 1 << (flag - b'A'))
}
