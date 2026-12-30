//! `ratrace [-o file] program [arg ...]` and `ratrace [-o file] pid` print the system calls of a
//! program, or of a process that runs, each in a line once it is done.  The kernel makes the text,
//! in `/proc/*/syscall`.  The lines go to descriptor 2, or into the file.
//!
//! A child that is forked meanwhile is traced too, by a `ratrace` of its own.  A program is in the
//! note group of `ratrace`, so an interrupt is for it, and the trace goes on.  For a process that
//! ran before an interrupt ends the trace, and the process goes on.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};

use libr9::{Error, File, Forked};

/// How long a process has to end its call after an interrupt until it is looked at again, in
/// milliseconds.
const PAUSE: u64 = 50;

/// The most bytes that the kernel's text of a call has.
const CALL_MAX: usize = 1024;

/// The most bytes of the reason for a stop that count.
const REASON_LEN: usize = 32;

/// The error for a process that has ended.
const GONE: &str = "process does not exist";

/// The error for a process that somebody else has started.
const NOT_STOPPED: &str = "process not stopped";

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
    _ = libr9::on_note(|note| note == "interrupt" || note == "hangup");
    if first.bytes().all(|byte| byte.is_ascii_digit()) {
        let pid = first.parse().ok().filter(|_| rest.is_empty()).unwrap_or_else(|| usage());
        if let Err(err) = trace(pid, "stop", &out, false) {
            libr9::fail(first, err);
        }
        wait_for(None);
        libr9::exits("");
    }
    let pid = start(first, rest, &out);
    if let Err(err) = trace(pid, "waitstop", &out, true) {
        libr9::report(first, err);
    }
    libr9::exits(&wait_for(Some(pid)))
}

fn usage() -> ! {
    libr9::usage("ratrace [-o file] pid | program [arg ...]")
}

/// Start `program`, which is in `/bin` if its name has no `/`.  It stops before its first
/// instruction.
fn start(program: &str, args: &[&str], out: &File) -> u64 {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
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
    }
}

/// Wait until all children have ended, and return the status of `pid`.
fn wait_for(pid: Option<u64>) -> String {
    let mut status = String::new();
    loop {
        match libr9::wait() {
            Ok(ended) if Some(ended.pid) == pid => status = ended.status,
            Err(err) if !err.is_interrupted() => return status,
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
/// goes on in any case.
fn trace(pid: u64, message: &str, out: &File, is_for_it: bool) -> Result<(), Error> {
    let traced = match Traced::open(pid) {
        Err(err) if err == GONE && message == "waitstop" => return Ok(()),
        traced => traced?,
    };
    let mut entry = None;
    let result = follow(&traced, message, out, is_for_it, &mut entry);
    if let Some(entry) = &entry {
        _ = print(out, entry);
    }
    match result {
        Err(err) if err == GONE => Ok(()),
        result => {
            _ = traced.send("nohang");
            _ = traced.send("start");
            result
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
    let mut is_new = message == "waitstop";
    loop {
        match traced.send(message) {
            Err(err) if err.is_interrupted() && is_for_it => {
                message = "stop";
                continue;
            }
            Err(err) if err.is_interrupted() => return Ok(()),
            sent => sent?,
        }
        if core::mem::take(&mut is_new) {
            traced.send("nohang")?;
        }
        message = "startsyscall";
        let reason = traced.reason()?;
        match reason.as_str() {
            "syscall" => {
                let text = read::<CALL_MAX>(&traced.call)?;
                match entry.take() {
                    None => *entry = Some(text),
                    Some(begun) => {
                        print(out, &whole(&begun, &text))?;
                        if let Some(child) = child_of(&begun, &text) {
                            trace_child(child, out, is_for_it);
                        }
                    }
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
}

/// Print `line` in one write, so that those of several processes don't mix.
fn print(out: &File, line: &str) -> Result<(), Error> {
    out.write(format!("{line}\n").as_bytes())
}

/// The line of a call whose text was `begun` at its entry and is `done` at its end.  An exec can't
/// show its path any more when it is done.
fn whole(begun: &str, done: &str) -> String {
    match done.rsplit_once(" = ") {
        Some((call, result)) if begun.contains('"') && !call.contains('"') => {
            format!("{begun} = {result}")
        }
        _ => done.into(),
    }
}

/// The child that the call has made, if it is a fork, which has its flags alone after its name.
fn child_of(begun: &str, done: &str) -> Option<u64> {
    let mut words = begun.rsplit(' ');
    let is_fork = words.next()?.starts_with("0x") && words.nth(1)? == "rfork";
    let result = done.rsplit_once(" = ")?.1.split(' ').next()?;
    result.parse().ok().filter(|&child| is_fork && child != 0)
}

/// Have another process trace `child`, which goes on without that if there can be none.
fn trace_child(child: u64, out: &File, is_for_it: bool) {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            if let Err(err) = trace(child, "waitstop", out, is_for_it) {
                libr9::fail(&format!("{child}"), err);
            }
            wait_for(None);
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {}
        Err(err) => {
            libr9::report(&format!("{child} is not traced"), err);
            _ = Traced::open(child).and_then(|child| child.send("start"));
        }
    }
}
