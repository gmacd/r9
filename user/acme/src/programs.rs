//! The processes that run commands.
//!
//! - One, the starter, is forked before the editor has any texts, as a fork shares all memory, and
//!   then what either changes is copied.  It reads each [`Request`] from its pipe and forks a
//!   keeper for it.  When the first process has ended, in whatever way, the pipe says so, and the
//!   starter ends all others.
//! - A keeper is there for each command, and is the parent of its shell.  It passes on what the
//!   command writes, waits for its end, and says all that in a [`Report`].
//! - Two more may help it: one writes the command's input, which may be more than a pipe holds and
//!   which the command may leave unread, and one passes on its errors when its output is collected.
//!
//! # Pipes
//!
//! The starter's pipe has requests in one direction and the reports of all keepers in the other.
//! For each report the pipe of the input gets one byte, and the first process looks at the reports
//! only when no input waits.  While it doesn't, the reports fill their pipe, and the keepers and
//! then the commands wait.
//!
//! The first process waits for the starter when a request is longer than the pipe holds.  The
//! starter waits for nobody, so that is short: only when a keeper can't be forked does it write, to
//! the pipe of the input, which would have to be full just then.
//!
//! A report must be one write that nothing cuts in two, so a keeper gets no notes while the first
//! process is there: `Kill` is a note to the command's own group, and the keeper sees that the
//! shell has ended.
//!
//! # A command
//!
//! Its shell and what that starts have the descriptors 0, 1 and 2, a copy of the name space and the
//! environment that the editor was started with, and a note group of their own.  The command has
//! ended when the shell has.  What is left behind may keep the pipes open; the keeper then stays,
//! and passes on what still comes.
//!
//! When the first process ends, each keeper sends the note `kill` to its command's group, and after
//! [`GRACE`] ends what is left of that.  Processes that went to another group stay.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, Ordering};

use acme::{Action, OUTPUT_MAX, REPORT_MAX, Report, Request, Session};
use libr9::{Dir, ERR_NOMEM, Error, File, Forked};

use crate::processes::{DETACHED, close_but, start, waiting, within};

const SHELL: &str = "/bin/rc";

/// The milliseconds that a keeper waits before it looks at something else.
const SOON: u64 = 200;

const SOON_NS: i64 = SOON as i64 * 1_000_000;

/// The nanoseconds after which a command has been running for long.
const LONG: i64 = 500_000_000;

/// The nanoseconds that a command has to end by itself, when the editor has.
const GRACE: i64 = 500_000_000;

const NOTE: &str = "kill";

/// The descriptors that a command has.  They are never closed by a [`File`], so in the processes
/// here they are always something, and no pipe.
const STANDARD: [u64; 3] = [0, 1, 2];

/// Whether this process is a keeper.
static IS_KEEPER: AtomicBool = AtomicBool::new(false);

/// Whether the editor has ended, so that a keeper is to end its command.
static IS_OVER: AtomicBool = AtomicBool::new(false);

/// Do what a note is for if this process is a keeper, and return whether it was for that.
pub fn is_kept(note: &str) -> bool {
    let is_end = note == "hangup" && IS_KEEPER.load(Ordering::Relaxed);
    if is_end {
        IS_OVER.store(true, Ordering::Relaxed);
    }
    is_end
}

/// The way to the starter, and what comes back.
pub struct Programs {
    /// The only descriptor of this end, whose close says that this process has ended.
    pipe: File,
    bytes: [u8; REPORT_MAX],
    len: usize,
}

impl Programs {
    /// Start the starter, which writes to `input` when a report waits.
    pub fn start(input: &File) -> Result<Programs, Error> {
        let (pipe, end) = File::pipe()?;
        start(DETACHED, &[&end, input], || {
            let result = serve(&end, input);
            write_to(&format!("#p/{}/notepg", libr9::own_pid()?), "hangup")?;
            result
        })?;
        Ok(Programs { pipe, bytes: [0; REPORT_MAX], len: 0 })
    }

    pub fn is_waiting(&self) -> bool {
        waiting(&self.pipe) > 0
    }

    /// Read some reports, of which some must wait, and do what they ask for.
    pub fn hear(&mut self, session: &mut Session) -> Result<(), Error> {
        self.len += self.pipe.read(&mut self.bytes[self.len..])?;
        let mut at = 0;
        while let Some((report, len)) = Report::parse(&self.bytes[at..self.len]) {
            if let Some((id, report)) = report {
                session.take_report(id, report);
            }
            at += len;
        }
        self.bytes.copy_within(at..self.len, 0);
        self.len -= at;
        self.carry_out(session);
        Ok(())
    }

    /// Do what the session wants done for its commands.
    pub fn carry_out(&self, session: &mut Session) {
        while let Some(action) = session.next_action() {
            match action {
                Action::Start { id, request } => {
                    if let Err(err) = self.pipe.write(&request) {
                        session.take_report(id, Report::Failed(err.as_str()));
                    }
                }
                Action::Kill { pid, is_forced: false } => drop(send_note(pid)),
                Action::Kill { pid, is_forced: true } => {
                    if let Ok(group) = group_of(pid) {
                        end_group(group);
                    }
                }
            }
        }
    }
}

fn write_to(path: &str, text: &str) -> Result<(), Error> {
    File::open(path, libr9::OWRITE)?.write(text.as_bytes())
}

/// Send the note that ends commands to the group of the process `pid`.
fn send_note(pid: u64) -> Result<(), Error> {
    write_to(&format!("#p/{pid}/notepg"), NOTE)
}

/// The number of the note group of the process `pid`, which must run.
fn group_of(pid: u64) -> Result<u64, Error> {
    libr9::file_number(&format!("#p/{pid}/noteid"))
}

/// The processes in the note group `group`.
fn members(group: u64) -> Vec<u64> {
    let entries = Dir::open("#p").and_then(|mut dir| dir.read_all()).unwrap_or_default();
    let pids = entries.iter().filter_map(|entry| entry.name.parse().ok());
    pids.filter(|&pid| group_of(pid) == Ok(group)).collect()
}

/// End all processes in the note group `group`, whatever they do with notes.
fn end_group(group: u64) {
    for pid in members(group) {
        let _ = write_to(&format!("#p/{pid}/ctl"), "kill");
    }
}

/// Take requests from `pipe` until its other end is closed.
fn serve(pipe: &File, input: &File) -> Result<(), Error> {
    let null = File::open("#c/null", libr9::ORDWR)?;
    STANDARD.into_iter().try_for_each(|fd| null.dup_to(fd))?;
    let mut head = [0; Request::HEAD];
    while read_whole(pipe, &mut head)? {
        let (id, len) = Request::head(&head);
        let mut bytes = Vec::new();
        let result = if bytes.try_reserve_exact(len).is_ok() {
            bytes.resize(len, 0);
            read_whole(pipe, &mut bytes)?;
            start_keeper(id, &bytes, pipe, input)
        } else {
            skip(pipe, len)?;
            Err(ERR_NOMEM.into())
        };
        if let Err(err) = result {
            input.write(format!("f{id} {err}\0").as_bytes())?;
        }
    }
    Ok(())
}

fn start_keeper(id: u32, request: &[u8], pipe: &File, input: &File) -> Result<u64, Error> {
    let flags = DETACHED | libr9::RFNAMEG | libr9::RFENVG;
    let [stdin, stdout, stderr] = STANDARD.map(File::from_fd);
    start(flags, &[&stdin, &stdout, &stderr, pipe, input], || {
        IS_KEEPER.store(true, Ordering::Relaxed);
        let teller = Teller { id, pipe, input };
        let begun = Request::parse(id, request).ok_or_else(|| "bad request".into());
        match begun.and_then(|request| Running::begin(&request, &teller)) {
            Ok(mut running) => {
                let result = running.follow(&teller);
                if result.is_err() {
                    running.end();
                }
                result
            }
            Err(why) => teller.tell(Report::Failed(&why)),
        }
    })
}

/// Fill `buf`, or return false when the file ends before that.
fn read_whole(file: &File, mut buf: &mut [u8]) -> Result<bool, Error> {
    while !buf.is_empty() {
        match file.read(buf)? {
            0 => return Ok(false),
            len => buf = &mut buf[len..],
        }
    }
    Ok(true)
}

/// Read `len` bytes for nothing.
fn skip(file: &File, mut len: usize) -> Result<(), Error> {
    let mut block = [0; REPORT_MAX];
    while len > 0 {
        match file.read(&mut block[..len.min(REPORT_MAX)])? {
            0 => break,
            count => len -= count,
        }
    }
    Ok(())
}

/// Where the reports of a command go.
struct Teller<'a> {
    id: u32,
    pipe: &'a File,
    input: &'a File,
}

impl Teller<'_> {
    fn tell(&self, report: Report) -> Result<(), Error> {
        self.pipe.write(report.write(self.id, &mut [0; REPORT_MAX]))?;
        self.input.write(b"o")
    }
}

/// A command, and the processes that help with it.
struct Running {
    shell: u64,
    /// The note group of the shell, unless that has ended already.
    group: Option<u64>,
    output: File,
    /// The process that passes on the errors, until it has ended.
    errors: Option<u64>,
    /// The process that writes the input, until it has ended.
    feeder: Option<u64>,
    status: Option<String>,
}

/// Start a child of a keeper, which is none.
fn start_helper(files: &[&File], work: impl FnOnce() -> Result<(), Error>) -> Result<u64, String> {
    let started = start(libr9::RFPROC | libr9::RFFDG, files, || {
        IS_KEEPER.store(false, Ordering::Relaxed);
        work()
    });
    started.map_err(no_process)
}

fn no_process(err: Error) -> String {
    format!("no process: {err}")
}

/// The two ends of a new pipe: that to read, and that to write.
fn pipe() -> Result<(File, File), String> {
    File::pipe().map_err(|err| format!("no pipe: {err}"))
}

/// Set or remove a variable, which the editor may have from another.
fn set(name: &str, value: &[u8]) -> Result<(), Error> {
    if value.is_empty() {
        let _ = libr9::path_remove(&format!("/env/{name}"));
        return Ok(());
    }
    libr9::putenv(name, value)
}

impl Running {
    fn begin(request: &Request, teller: &Teller) -> Result<Running, String> {
        libr9::path_chdir(request.dir).map_err(|err| format!("{}: {err}", request.dir))?;
        for (name, value) in
            [("%", request.file), ("winid", request.window), ("acmeaddr", request.place)]
        {
            set(name, value).map_err(|err| format!("${name}: {err}"))?;
        }
        let (output, to_output) = pipe()?;
        let errors = if request.is_collected { Some(pipe()?) } else { None };
        let input = if request.input.is_some() { Some(pipe()?) } else { None };
        let helper = match &errors {
            Some((errors, _)) => {
                let files = [errors, teller.pipe, teller.input];
                Some(start_helper(&files, || pass_errors(errors, teller))?)
            }
            None => None,
        };
        let feeder = match (&input, request.input) {
            (Some((_, to)), Some(pieces)) => {
                Some(start_helper(&[to], || pieces.iter().try_for_each(|piece| to.write(piece)))?)
            }
            _ => None,
        };
        let input = input.as_ref().map(|(input, _)| input);
        let to_errors = errors.as_ref().map_or(&to_output, |(_, to)| to);
        let flags = libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG;
        let shell = match libr9::fork(flags).map_err(no_process)? {
            Forked::Parent(shell) => shell,
            Forked::Child => {
                become_shell(request.command, [input, Some(&to_output), Some(to_errors)])
            }
        };
        let group = group_of(shell).ok();
        Ok(Running { shell, group, output, errors: helper, feeder, status: None })
    }

    /// Pass on what the command does until nothing more comes of it.  It is an error when the
    /// editor ends first.
    fn follow(&mut self, teller: &Teller) -> Result<(), Error> {
        teller.tell(Report::Started(self.shell))?;
        let start = libr9::nsec();
        let (mut is_long, mut is_open, mut look_at) = (false, true, start + SOON_NS);
        while self.status.is_none() {
            let now = libr9::nsec();
            if !is_long && now - start >= LONG {
                is_long = true;
                teller.tell(Report::Long)?;
            }
            if is_open && now < look_at {
                is_open = self.pass(OUTPUT_MAX, teller)? != Some(0);
            } else if is_open && group_of(self.shell).is_ok() {
                look_at = now + SOON_NS;
            } else {
                self.wait()?;
            }
        }
        if let Some(feeder) = self.feeder {
            let _ = write_to(&format!("#p/{feeder}/ctl"), "kill");
        }
        let mut left = if is_open { waiting(&self.output) } else { 0 };
        while left > 0
            && let Some(len @ 1..) = self.pass(left, teller)?
        {
            left -= len;
        }
        let end = libr9::nsec() + SOON_NS;
        while self.errors.is_some() && libr9::nsec() < end {
            self.wait()?;
        }
        teller.tell(Report::Ended(self.status.as_deref().unwrap_or_default()))?;
        while is_open {
            is_open = self.pass(OUTPUT_MAX, teller)? != Some(0);
        }
        while self.errors.is_some() {
            self.wait()?;
        }
        teller.tell(Report::Gone)
    }

    /// Pass on at most `most` bytes that the command writes, and return how many: none is the end,
    /// and `None` means that nothing came soon.
    fn pass(&self, most: usize, teller: &Teller) -> Result<Option<usize>, Error> {
        check_over()?;
        let mut block = [0; OUTPUT_MAX];
        let len = most.min(OUTPUT_MAX);
        match within(SOON, || self.output.read(&mut block[..len])) {
            Err(err) if err.is_interrupted() => Ok(None),
            Err(_) | Ok(0) => Ok(Some(0)),
            Ok(len) => teller.tell(Report::Output(&block[..len])).map(|()| Some(len)),
        }
    }

    /// Wait a moment for the end of a child.
    fn wait(&mut self) -> Result<(), Error> {
        check_over()?;
        match within(SOON, libr9::wait) {
            Ok(ended) if ended.pid == self.shell => self.status = Some(ended.status),
            Ok(ended) => {
                for helper in [&mut self.errors, &mut self.feeder] {
                    helper.take_if(|pid| *pid == ended.pid);
                }
            }
            Err(err) if err.is_interrupted() => {}
            Err(err) => {
                self.status.get_or_insert_with(|| err.as_str().into());
                self.errors = None;
            }
        }
        Ok(())
    }

    /// End the command, as the editor has.
    fn end(&self) {
        let Some(group) = self.group else { return };
        let _ = send_note(self.shell);
        let end = libr9::nsec() + GRACE;
        while !members(group).is_empty() && libr9::nsec() < end {
            libr9::sleep(20);
        }
        end_group(group);
    }
}

/// Fail when the editor has ended.
fn check_over() -> Result<(), Error> {
    if IS_OVER.load(Ordering::Relaxed) { Err("the editor has ended".into()) } else { Ok(()) }
}

/// Pass on what comes from `errors`.
fn pass_errors(errors: &File, teller: &Teller) -> Result<(), Error> {
    let mut block = [0; OUTPUT_MAX];
    loop {
        match errors.read(&mut block)? {
            0 => return Ok(()),
            len => teller.tell(Report::Errors(&block[..len]))?,
        }
    }
}

/// Become the shell that runs `command`, with the descriptors `files` in place of the standard
/// ones where there are any, and no others.
fn become_shell(command: &str, files: [Option<&File>; 3]) -> ! {
    for (file, fd) in files.into_iter().zip(STANDARD) {
        if let Some(Err(err)) = file.map(|file| file.dup_to(fd)) {
            libr9::exits(err.as_str())
        }
    }
    let standard = STANDARD.map(File::from_fd);
    close_but(&standard.each_ref());
    libr9::exec(SHELL, &["-c", command]);
    libr9::fail(SHELL, libr9::last_error())
}
