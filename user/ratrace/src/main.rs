//! `ratrace [-o file] program [arg ...]` and `ratrace [-o file] pid` print the system calls of a
//! program, or of a process that runs, each in a line once it is done.  The kernel makes the text,
//! in `/proc/*/syscall`.  The lines go to descriptor 2, or into the file.
//!
//! A child that is forked meanwhile is traced too, by a `ratrace` of its own, which nobody waits
//! for when the program was started here.  A program is in the note group of `ratrace`, so an
//! interrupt is for it, and the trace goes on.  For a process that ran before, an interrupt ends the
//! trace, and the process goes on.
//!
//! Whatever ends the trace, the process is started again, and so is a child that nobody traces.  So
//! `ratrace` takes every note: one that ended it would leave them stopped.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};
use core::sync::atomic::{AtomicBool, Ordering};

use libr9::{Error, File, Forked};

/// How long a process has to end its call after an interrupt until it is looked at again, in
/// milliseconds.
const PAUSE: u64 = 50;

/// The most bytes that the kernel's text of a call has.
const CALL_MAX: usize = 1024;

/// The most bytes of the reason for a stop that count.
const REASON_LEN: usize = 32;

/// The reason for a stop at the end of a call.
const DONE: &str = "syscall done";

/// The error for a process that has ended.
const GONE: &str = "process does not exist";

/// The error for a process that somebody else has started.
const NOT_STOPPED: &str = "process not stopped";

/// Whether an interrupt or the end of the window has come.
static IS_INTERRUPTED: AtomicBool = AtomicBool::new(false);

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut out = File::from_fd(2);
    while let Some(flag) = flags.next_flag() {
        match (flag, flags.value()) {
            ('o', Some(path)) => {
                out = File::create(path, libr9::OWRITE, 0o666)
                    .unwrap_or_else(|err| libr9::fail(path, err));
            }
            _ => usage(),
        }
    }
    let operands: Vec<&str> = flags.operands().collect();
    let Some((&first, rest)) = operands.split_first() else { usage() };
    _ = libr9::on_note(|note| {
        let ends = note == "interrupt" || note == "hangup";
        IS_INTERRUPTED.fetch_or(ends, Ordering::Relaxed);
        true
    });
    if first.bytes().all(|byte| byte.is_ascii_digit()) {
        let pid = first.parse().ok().filter(|_| rest.is_empty()).unwrap_or_else(|| usage());
        join(pid, first, &out);
        libr9::exits("");
    }
    let pid = start(first, rest, &out);
    if let Err(err) = trace(pid, "stop", &out, true) {
        libr9::report(first, err);
    }
    libr9::exits(&status_of(pid))
}

/// Trace the process `pid`, which is given as `name`, and wait until its children are traced no
/// more: each of their tracers has an end of a pipe.
fn join(pid: u64, name: &str, out: &File) {
    let (reader, writer) = File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err));
    if let Err(err) = trace(pid, "stop", out, false) {
        libr9::fail(name, err);
    }
    _ = writer.close();
    _ = reader.read(&mut [0]);
}

fn usage() -> ! {
    libr9::usage("ratrace [-o file] pid | program [arg ...]")
}

/// Start `program`, which is in `/bin` if its name has no `/`, and wait until it is about to do its
/// first instruction.  Its later programs aren't stopped.
fn start(program: &str, args: &[&str], out: &File) -> u64 {
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            let hang = || {
                let own = libr9::own_pid()?;
                File::open(&format!("/proc/{own}/ctl"), libr9::OWRITE)?.write(b"hang")
            };
            if let Err(err) = hang() {
                libr9::fail("hang", err);
            }
            if out.fd() > 2 {
                _ = File::from_fd(out.fd()).close();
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
    let ready = Traced::open(pid).and_then(|traced| {
        traced.send_again("waitstop")?;
        traced.send_again("nohang")
    });
    match ready {
        Err(err) if err != GONE => {
            _ = Traced::open(pid).and_then(|traced| traced.send("kill"));
            libr9::fail(program, err)
        }
        _ => pid,
    }
}

/// Wait until the child `pid` has ended, and return its status.
fn status_of(pid: u64) -> String {
    loop {
        match libr9::wait() {
            Ok(ended) if ended.pid == pid => return ended.status,
            Err(err) if !err.is_interrupted() => return String::new(),
            _ => {}
        }
    }
}

/// The files of a process that is traced.
struct Traced {
    control: File,
    call: File,
}

impl Traced {
    fn open(pid: u64) -> Result<Traced, Error> {
        let open = |name, mode| File::open(&format!("/proc/{pid}/{name}"), mode);
        Ok(Traced { control: open("ctl", libr9::ORDWR)?, call: open("syscall", libr9::OREAD)? })
    }

    /// Send `message`.  This is one call, since another after an interrupt would ask for something
    /// else.
    fn send(&self, message: &str) -> Result<(), Error> {
        let sent = libr9::pwrite(self.control.fd(), message.as_bytes(), 0);
        sent.map(|_| ()).ok_or_else(libr9::last_error)
    }

    /// Send `message`, which may be sent again when a note comes meanwhile.
    fn send_again(&self, message: &str) -> Result<(), Error> {
        loop {
            match self.send(message) {
                Err(err) if err.is_interrupted() => {}
                sent => return sent,
            }
        }
    }

    /// Why the process is stopped, empty when it is not.
    fn reason(&self) -> Result<String, Error> {
        let text = read::<REASON_LEN>(&self.control)?;
        Ok(text.split_once(' ').map_or(String::new(), |(_, reason)| reason.into()))
    }
}

/// The start of `file`, without the end of the line.
fn read<const MAX: usize>(file: &File) -> Result<String, Error> {
    let mut buf = [0; MAX];
    let len = libr9::pread(file.fd(), &mut buf, 0).ok_or_else(libr9::last_error)?;
    Ok(String::from_utf8_lossy(&buf[..len]).trim_end_matches('\n').into())
}

/// Print the calls of the process `pid`, which `message` stops or waits for, up to its end or to
/// that of the trace.  An interrupt ends the trace unless the note `is_for_it` too.  The process
/// goes on in any case.  One that is gone when it is to be stopped is an error.
fn trace(pid: u64, message: &str, out: &File, is_for_it: bool) -> Result<(), Error> {
    let traced = match Traced::open(pid) {
        Err(err) if err == GONE && (is_for_it || message == "waitstop") => return Ok(()),
        traced => traced?,
    };
    let mut entry = None;
    let result = follow(&traced, message, out, is_for_it, &mut entry);
    if result.as_ref().is_err_and(|err| *err == GONE) {
        return entry.map_or(Ok(()), |entry| print(out, &entry));
    }
    if entry.as_deref().is_some_and(is_fork) {
        free_child(&traced);
    }
    _ = traced.send("start");
    result
}

/// Wait until the fork that the process is in is done, and have its child go on, which stops else.
fn free_child(traced: &Traced) {
    while traced.send_again("stop").is_ok() {
        match traced.reason().as_deref() {
            Ok("pending") => _ = libr9::sleep(PAUSE),
            Ok(DONE) => {
                let done = read::<CALL_MAX>(&traced.call);
                if let Some(child) = done.ok().as_deref().and_then(child_of) {
                    start_untraced(child);
                }
                return;
            }
            _ => return,
        }
    }
}

/// As [`trace`], leaving the process as it is at the end.  `entry` is the call that it has begun.
fn follow(
    traced: &Traced,
    message: &str,
    out: &File,
    is_for_it: bool,
    entry: &mut Option<String>,
) -> Result<(), Error> {
    let mut message = message;
    while is_for_it || !IS_INTERRUPTED.load(Ordering::Relaxed) {
        match traced.send(message) {
            Err(err) if err.is_interrupted() => {
                message = "stop";
                continue;
            }
            sent => sent?,
        }
        message = "startsyscall";
        let reason = traced.reason()?;
        match reason.as_str() {
            "syscall" => {
                let text = read::<CALL_MAX>(&traced.call)?;
                if matches!(name_of(&text), Some("exits" | "exitsall")) {
                    print(out, &text)?;
                } else {
                    *entry = Some(text);
                }
            }
            DONE => {
                let text = read::<CALL_MAX>(&traced.call)?;
                if let Some(begun) = entry.take() {
                    let printed = print(out, &whole(&begun, &text));
                    if let Some(child) = child_of(&text) {
                        trace_child(child, out, is_for_it);
                    }
                    printed?;
                }
            }
            "pending" => {
                libr9::sleep(PAUSE);
                message = "stop";
            }
            "breakpoint" => return Ok(()),
            "" => return Err(NOT_STOPPED.into()),
            _ if reason.starts_with("broken") => return Err(GONE.into()),
            _ => {}
        }
    }
    Ok(())
}

/// Print `line` in one write, so that those of several processes don't mix.
fn print(out: &File, line: &str) -> Result<(), Error> {
    out.write(format!("{line}\n").as_bytes())
}

/// The line of a call whose text was `begun` at its entry and is `done` at its end.  An exec can't
/// show its path any more when it is done.
fn whole(begun: &str, done: &str) -> String {
    match done.rsplit_once(" = ") {
        Some((_, result)) if name_of(begun) == Some("exec") => format!("{begun} = {result}"),
        _ => done.into(),
    }
}

/// The name of the call in the line `text`, after the pid and the name of the process.
fn name_of(text: &str) -> Option<&str> {
    text.split(' ').nth(2)
}

fn is_fork(text: &str) -> bool {
    name_of(text) == Some("rfork")
}

/// The child that the call has made which is `done`, if it is a fork.
fn child_of(done: &str) -> Option<u64> {
    let result = done.rsplit_once(" = ")?.1.split(' ').next()?;
    result.parse().ok().filter(|&child| child != 0 && is_fork(done))
}

/// Have another process trace `child`, which goes on without that if there can be none.  Nobody
/// waits for that process, so that it is gone with the child.
fn trace_child(child: u64, out: &File, is_for_it: bool) {
    let forked = loop {
        match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT) {
            Err(err) if err.is_interrupted() => {}
            forked => break forked,
        }
    };
    match forked {
        Ok(Forked::Child) => {
            if let Err(err) = trace(child, "waitstop", out, is_for_it) {
                libr9::fail(&format!("{child}"), err);
            }
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {}
        Err(err) => {
            libr9::report(&format!("{child} is not traced"), err);
            start_untraced(child);
        }
    }
}

/// Have the process `child` go on, or not stop at its first call.
fn start_untraced(child: u64) {
    _ = Traced::open(child).and_then(|child| child.send_again("start"));
}
