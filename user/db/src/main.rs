//! `db pid` and `db program [arg ...]` debug a process, which stops, or a program from its first
//! instruction on.  Commands are read from descriptor 0, a line each, and [`debug::session`] does
//! them.  An interrupt stops the process, and the end of the input has it go on, as `quit` does.
//! So does the end of the window, but nothing is printed any more then.
//!
//! A program of several threads, processes that share its memory, stops and goes on as a whole.
//!
//! The process is known by its files in `/proc` alone.  A program is started in a note group of
//! its own, so that an interrupt is for `db`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};
use core::fmt::{self, Write};
use core::sync::atomic::{AtomicBool, Ordering};

use debug::names::HEADER_LEN;
use debug::session::{Failure, Next, Process, REASON_LEN, Registers, Session};
use debug::{Identity, Names, names_range, read_names, records};
use libr9::{Error, File, Forked, Input, Output, OwnedStat};

/// The file of the crashes, and the most bytes that are read of it.
const CRASHES: &str = "/proc/crash";
const CRASHES_MAX: usize = 64 << 10;

/// How long the process has until it is looked at again, in milliseconds.
const PAUSE: u64 = 10;

/// What stands before a command that is typed.
const PROMPT: &[u8] = b"db> ";

/// The error for a process that a processor has.
const RUNNING: &str = "process is running";

/// The error for a process that has ended.
const GONE: &str = "process does not exist";

/// The error for a process of another user.
const DENIED: &str = "permission denied";

/// The error for an address that no segment has.
const NO_MEMORY: &str = "bad address";

/// The error for memory that the process had before an exec.
const REPLACED: &str = "process runs another program now";

/// The room for the pids of all threads, so that one read has them as they are at one moment.
const MEMBERS_LEN: usize = 4096;

/// Whether a note came since the last command, and whether one said that the window is gone.
static IS_INTERRUPTED: AtomicBool = AtomicBool::new(false);
static IS_HUNG_UP: AtomicBool = AtomicBool::new(false);

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let operands: Vec<&str> = flags.operands().collect();
    let Some((&first, rest)) = operands.split_first() else { usage() };
    let is_number = first.bytes().all(|byte| byte.is_ascii_digit());
    let is_child = !is_number;
    _ = libr9::on_note(take_note);
    let pid = match (is_number, rest) {
        (true, []) => first.parse().unwrap_or_else(|_| usage()),
        (true, _) => usage(),
        _ => start(first, rest),
    };
    let mut files = Files::open(pid).unwrap_or_else(|err| match is_child {
        true => end(pid, is_child, err),
        false => libr9::fail(first, err),
    });
    let names = names(pid);
    files.header = names.as_ref().ok().and_then(|names| names.first_chunk().copied());
    let names = match names.as_ref().map(|names| Names::parse(names)) {
        Ok(Ok(names)) => Some(names),
        Ok(Err(err)) => no_names(pid, err.as_str().into()),
        Err(err) => no_names(pid, *err),
    };
    let mut session = Session::new(files, names.as_ref());
    let mut out = Text(Output::stdout());
    if let Err(failure) = session.stop(&mut out) {
        failed(&mut session, pid, is_child, first, failure);
    }
    commands(&mut session, &mut out, pid, is_child);
    out.0.flush();
}

/// Remember the notes that end a command or the program.
fn take_note(note: &str) -> bool {
    let is_hangup = note == "hangup";
    let is_known = is_hangup || note == "interrupt";
    IS_HUNG_UP.fetch_or(is_hangup, Ordering::Relaxed);
    IS_INTERRUPTED.fetch_or(is_known, Ordering::Relaxed);
    is_known
}

fn usage() -> ! {
    libr9::usage("db pid | program [arg ...]")
}

/// Do the commands of the input, up to its end.
fn commands(session: &mut Session<Files>, out: &mut Text, pid: u64, is_child: bool) {
    let mut input = Input::stdin();
    let is_typed = File::stdin().is_console();
    let mut line = Vec::new();
    loop {
        if IS_HUNG_UP.load(Ordering::Relaxed) {
            return hang_up(session);
        }
        if is_typed {
            out.0.write(PROMPT);
        }
        out.0.flush();
        let read = input.line_into(&mut line);
        IS_INTERRUPTED.store(false, Ordering::Relaxed);
        let next = match read {
            Ok(true) => match str::from_utf8(&line) {
                Ok(line) => session.command(line, out),
                Err(_) => Err(Failure::Command("that is no text")),
            },
            Ok(false) => at_end(session),
            Err(err) if err.is_interrupted() => {
                if is_typed {
                    out.0.write(b"\n");
                }
                continue;
            }
            Err(err) => {
                libr9::report("input", err);
                at_end(session)
            }
        };
        match next {
            Ok(Next::Command) => {}
            Ok(Next::Quit) => return,
            Err(failure) => {
                out.0.flush();
                let line = str::from_utf8(&line).unwrap_or("command");
                failed(session, pid, is_child, line.trim(), failure);
            }
        }
    }
}

/// Have the process go on at the end of the input.  This is tried again when it fails, after a while,
/// unless the process is another user's by now.
fn at_end(session: &mut Session<Files>) -> Result<Next, Failure<Error>> {
    match session.leave() {
        Err(Failure::Process(err)) if err == DENIED && session.is_over() => {}
        Err(failure) => {
            libr9::sleep(PAUSE);
            return Err(failure);
        }
        Ok(()) => {}
    }
    Ok(Next::Quit)
}

/// Have the process go on when nobody reads what is printed.  It may have to end a call first, and
/// that is waited for whatever notes come.
fn hang_up(session: &mut Session<Files>) {
    if let Ok(null) = File::open("/dev/null", libr9::OWRITE) {
        _ = null.dup_to(1).and_then(|()| null.dup_to(2));
    }
    loop {
        IS_INTERRUPTED.store(false, Ordering::Relaxed);
        IS_HUNG_UP.store(false, Ordering::Relaxed);
        if session.leave().is_ok() || session.is_over() {
            return;
        }
        libr9::sleep(PAUSE);
    }
}

/// Say why `what` was not done, and end if the program has.  One that crashed is still there.
fn failed(
    session: &mut Session<Files>,
    pid: u64,
    is_child: bool,
    what: &str,
    failure: Failure<Error>,
) {
    match failure {
        Failure::Process(err) if err == GONE && session.is_over() => end(pid, is_child, err),
        Failure::Process(err) => libr9::report(what, err),
        Failure::Command(why) => libr9::report(what, why.into()),
        Failure::Output => libr9::exits("write error"),
    }
}

/// End, as the process is gone or can't be had because of `err`.
fn end(pid: u64, is_child: bool, err: Error) -> ! {
    if err != GONE {
        libr9::fail(&format!("{pid}"), err)
    }
    let status = if is_child { status_of(pid) } else { String::new() };
    let colon = if status.is_empty() { "" } else { ": " };
    libr9::println!("{pid} ended{colon}{status}");
    libr9::exits("")
}

/// The status that the child `pid` ended with.
fn status_of(pid: u64) -> String {
    loop {
        match libr9::wait() {
            Ok(ended) if ended.pid == pid => return ended.status,
            Err(err) if !err.is_interrupted() => return String::new(),
            _ => {}
        }
    }
}

fn no_names<'a>(pid: u64, err: Error) -> Option<Names<'a>> {
    libr9::report(&format!("{pid}: no names"), err);
    None
}

/// Start `program`, which is in `/bin` if its name has no `/`, and wait until it is about to do its
/// first instruction.  Its children and its later programs aren't stopped.
fn start(program: &str, args: &[&str]) -> u64 {
    let send = |pid, message: &str| {
        File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE)?.write(message.as_bytes())
    };
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG) {
        Ok(Forked::Child) => {
            if let Err(err) = libr9::own_pid().and_then(|own| send(own, "hang")) {
                libr9::fail("hang", err)
            }
            if program.contains('/') {
                libr9::exec(program, args);
            } else {
                libr9::exec(&format!("/bin/{program}"), args);
            }
            libr9::fail(program, libr9::last_error())
        }
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => libr9::fail("fork", err),
    };
    if let Err(err) = send(pid, "waitstop").and_then(|()| send(pid, "nohang")) {
        if err != GONE {
            _ = send(pid, "kill");
        }
        end(pid, true, err)
    }
    pid
}

/// The table of names of the program that the process `pid` runs, unchecked.
fn names(pid: u64) -> Result<Vec<u8>, Error> {
    let file = File::open(&format!("/proc/{pid}/text"), libr9::OREAD)?;
    read_names(|at, buf| read_all(&file, at, buf)).map_err(|wrong| wrong.0)
}

/// How the table of names of the program in `file` starts.  That has the checksum of the rest, so
/// two programs for which it is the same have the same names.
fn header(file: &File) -> Result<Header, Error> {
    let mut header = [0; HEADER_LEN];
    names_range(|at, buf| read_all(file, at, buf))
        .and_then(|range| read_all(file, range.start, &mut header))
        .map_err(|wrong| wrong.0)?;
    Ok(header)
}

/// The header for the program that the process `pid` crashed in, whose file the kernel has closed.
/// Only the very file that ran is opened, which its record tells.
fn crashed_header(pid: u64) -> Result<Header, Error> {
    let mut text = Vec::new();
    text.try_reserve_exact(CRASHES_MAX).map_err(|_| libr9::ERR_NOMEM)?;
    text.resize(CRASHES_MAX, 0);
    let file = File::open(CRASHES, libr9::OREAD)?;
    let mut len = 0;
    while len < text.len() {
        match read_at(&file, len as u64, &mut text[len..])? {
            0 => break,
            more => len += more,
        }
    }
    let text = str::from_utf8(&text[..len]).map_err(|_| "not text")?;
    let crash = records(text).flatten().filter(|crash| crash.pid == pid).last();
    let crash = crash.ok_or("no crash is recorded")?;
    let path = crash.text.ok_or("no exec started it")?;
    let check = |stat: OwnedStat| {
        let (kind, device) = (stat.ty, stat.dev);
        crash.check_file(Identity { kind, device, path: stat.qid.path, version: stat.qid.version })
    };
    check(libr9::path_stat(path)?)?;
    let file = File::open(path, libr9::OREAD)?;
    let header = header(&file)?;
    check(file.stat()?)?;
    Ok(header)
}

/// Read all of `buf` from `at` on, where a program that is whole has that much.
fn read_all(file: &File, at: u64, buf: &mut [u8]) -> Result<(), Wrong> {
    let mut done = 0;
    while done < buf.len() {
        let place = at.checked_add(done as u64).ok_or(debug::Error::NotElf)?;
        match read_at(file, place, &mut buf[done..]).map_err(Wrong)? {
            0 => return Err(debug::Error::NotElf.into()),
            len => done += len,
        }
    }
    Ok(())
}

/// Why a program's names can't be had.
struct Wrong(Error);

impl From<debug::Error> for Wrong {
    fn from(err: debug::Error) -> Wrong {
        Wrong(err.as_str().into())
    }
}

/// Read once from `file` at `at`, of which a file has fewer than a signed number can say.
fn read_at(file: &File, at: u64, buf: &mut [u8]) -> Result<usize, Error> {
    let at = i64::try_from(at).map_err(|_| Error::from("bad address"))?;
    libr9::pread(file.fd(), buf, at).ok_or_else(libr9::last_error)
}

/// The output, for text that is formatted.
struct Text(Output);

impl Write for Text {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.write(text.as_bytes());
        Ok(())
    }
}

/// How a table of names starts.
type Header = [u8; HEADER_LEN];

/// The files of the current thread, the one that tells of all threads, whoever of them has left, and
/// which names are used for the program.
struct Files {
    pid: u64,
    members: File,
    header: Option<Header>,
    registers: File,
    memory: File,
    control: File,
}

impl Files {
    fn open(pid: u64) -> Result<Files, Error> {
        Files::open_beside(pid, open_members(pid)?, None)
    }

    /// The files of the thread `pid` of the program that `members` and `header` are of.
    fn open_beside(pid: u64, members: File, header: Option<Header>) -> Result<Files, Error> {
        let open = |name: &str, mode| File::open(&format!("/proc/{pid}/{name}"), mode);
        Ok(Files {
            pid,
            members,
            header,
            registers: open("regs", libr9::OREAD)?,
            memory: open_memory(pid)?,
            control: open("ctl", libr9::ORDWR)?,
        })
    }

    /// The threads, the lowest pid first.  When none is left the current one may run another program,
    /// which it is alone in then.
    fn members(&mut self) -> Result<Vec<u64>, Error> {
        let found = self.members_of_memory()?;
        if !found.is_empty() {
            return Ok(found);
        }
        self.members = open_members(self.pid)?;
        self.members_of_memory()
    }

    /// Fail with [`GONE`] if the current thread has left the others for another program, whose files
    /// its own are by now.
    fn check_member(&mut self) -> Result<(), Error> {
        if self.members()?.contains(&self.pid) { Ok(()) } else { Err(GONE.into()) }
    }

    fn write_control(&self, message: &str) -> Result<(), Error> {
        let sent = libr9::pwrite(self.control.fd(), message.as_bytes(), 0);
        sent.map(|_| ()).ok_or_else(libr9::last_error)
    }

    fn members_of_memory(&self) -> Result<Vec<u64>, Error> {
        let mut text = Vec::new();
        let mut piece = [0; MEMBERS_LEN];
        loop {
            match read_at(&self.members, text.len() as u64, &mut piece)? {
                0 => break,
                len => text.extend_from_slice(&piece[..len]),
            }
        }
        let text = str::from_utf8(&text).map_err(|_| Error::from("bad threads"))?;
        text.lines().map(|line| line.parse().map_err(|_| Error::from("bad threads"))).collect()
    }

    /// Do `read` once more when a thread that was asleep in a call has just come out of that, after
    /// a wait until it is stopped.
    fn when_still<T>(
        &mut self,
        mut read: impl FnMut(&mut Files) -> Result<T, Error>,
    ) -> Result<T, Error> {
        loop {
            match read(self) {
                Err(err) if err == RUNNING => self.send("stopall")?,
                done => return done,
            }
        }
    }

    /// Read from the memory, or from that of the program that the process runs by now, when it is
    /// another.  Writes go there too after that, and not before anybody has looked at it.
    fn read_memory(&mut self, at: u64, buf: &mut [u8]) -> Result<usize, Error> {
        let read = read_at(&self.memory, at, buf);
        if read.as_ref().is_err_and(|err| *err == REPLACED) {
            let memory = open_memory(self.pid)?;
            self.check_member()?;
            self.memory = memory;
            return read_at(&self.memory, at, buf);
        }
        read
    }
}

fn open_members(pid: u64) -> Result<File, Error> {
    File::open(&format!("/proc/{pid}/members"), libr9::OREAD)
}

fn open_memory(pid: u64) -> Result<File, Error> {
    File::open(&format!("/proc/{pid}/mem"), libr9::ORDWR)
}

impl Process for Files {
    type Error = Error;

    fn registers(&mut self) -> Result<Registers, Error> {
        let mut bytes = [0; size_of::<Registers>()];
        if self.when_still(|files| read_at(&files.registers, 0, &mut bytes))? < bytes.len() {
            return Err("the registers are cut short".into());
        }
        self.check_member()?;
        let words = bytes.as_chunks().0;
        Ok(core::array::from_fn(|i| u64::from_le_bytes(words[i])))
    }

    fn read(&mut self, at: u64, buf: &mut [u8]) -> Result<usize, Error> {
        self.when_still(|files| files.read_memory(at, buf))
            .or_else(|err| if err == NO_MEMORY { Ok(0) } else { Err(err) })
    }

    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), Error> {
        let at = i64::try_from(at).map_err(|_| Error::from("bad address"))?;
        self.when_still(|files| files.memory.write_at(bytes, at))
    }

    fn current(&self) -> u64 {
        self.pid
    }

    /// One that has become another user's is none of them any more.  It had the memory for itself.
    fn next(&mut self, after: u64) -> Result<Option<u64>, Error> {
        match self.members() {
            Err(err) if err == GONE || err == DENIED => Ok(None),
            members => Ok(members?.into_iter().find(|&pid| pid > after)),
        }
    }

    /// The files are opened first, since those of one that is still a thread after that are the
    /// program's.
    fn select(&mut self, pid: u64) -> Result<bool, Error> {
        let members = self.members.dup()?;
        let files = match Files::open_beside(pid, members, self.header) {
            Err(err) if err == GONE => return Ok(false),
            files => files?,
        };
        let is_member = self.members_of_memory()?.contains(&pid);
        if is_member {
            *self = files;
        }
        Ok(is_member)
    }

    fn follow(&mut self) -> Result<bool, Error> {
        let members = match self.members() {
            Err(err) if err == GONE => return Ok(false),
            found => found?,
        };
        if members.is_empty() || members.contains(&self.pid) {
            return Ok(false);
        }
        for pid in members {
            if self.select(pid)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// This is one call, since another after an interrupt would ask for something else.  A thread that
    /// has left just before a stop of all goes on in its other program.
    fn send(&mut self, message: &str) -> Result<(), Error> {
        self.write_control(message)?;
        let checked = if message == "stopall" { self.check_member() } else { Ok(()) };
        if checked.is_err() {
            _ = self.write_control("start");
        }
        checked
    }

    fn reason<'a>(&mut self, buf: &'a mut [u8; REASON_LEN]) -> Result<&'a str, Error> {
        let len = read_at(&self.control, 0, buf)?;
        let text = str::from_utf8(&buf[..len]).map_err(|_| Error::from("bad reason"))?;
        Ok(text.trim_end().split_once(' ').map_or("", |(_, reason)| reason))
    }

    fn pause(&mut self) -> Result<(), Error> {
        let is_slept = libr9::sleep(PAUSE);
        if !is_slept || self.is_interrupted() {
            return Err("interrupted".into());
        }
        Ok(())
    }

    /// The text is that of the program which runs now, whenever it is read.  Whatever is wrong with
    /// it, the names are not known to be right then.
    fn is_same_program(&mut self) -> Result<bool, Error> {
        loop {
            let text = File::open(&format!("/proc/{}/text", self.pid), libr9::OREAD);
            let found = match text.and_then(|file| header(&file)) {
                Err(err) if err == GONE => return Err(err),
                Err(err) if !err.is_interrupted() => crashed_header(self.pid),
                found => found,
            };
            match found {
                Err(err) if err.is_interrupted() => {}
                found => return Ok(found.ok() == self.header),
            }
        }
    }

    fn is_interrupted(&mut self) -> bool {
        IS_INTERRUPTED.load(Ordering::Relaxed) || IS_HUNG_UP.load(Ordering::Relaxed)
    }
}
