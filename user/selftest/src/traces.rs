//! The checks of `startsyscall`, `syscall` and `ratrace`.

use super::harness::{capture, expect, read_file, remove_all, write_file};
use super::interrupt::{child, falls_asleep};
use super::notes::collect;
use super::stops::{expect_reason, expect_refused, expect_sent};
use super::*;

/// What is traced, and where the trace goes.
const DATA: &str = "/tmp/traced";
const TRACE: &str = "/tmp/trace";

/// What a program that is traced writes.
const COPY: &str = "/tmp/copied";

/// How often the process that is joined does its calls.
const TURNS: usize = 50;

/// How many children a program has, one after another.  That is more than there can be processes.
const CHILDREN: usize = 80;

/// How often a process that forks is left at some moment.
const JOINS: u64 = 12;

/// Run every check.
pub fn check() {
    check_the_stops();
    check_a_kill();
    write_file(DATA, b"one\ntwo\n");
    check_a_program();
    check_the_children();
    check_the_ends();
    check_a_running_process();
    check_many_children();
    check_a_long_call();
    check_a_closed_pipe();
    check_the_forks();
    check_a_done_call();
    remove_all(&[DATA, TRACE, COPY]);
    libr9::println!("traces: ok");
}

/// What the kernel says of the call of the process `pid`.
fn call_of(pid: u64) -> String {
    let text = read_file(&alloc::format!("/proc/{pid}/syscall"));
    String::from_utf8_lossy(&text).into()
}

/// Whether `line` has `parts` in this order, the first at its start or after the pid.
fn has(line: &str, parts: &[&str]) -> bool {
    let mut rest = line;
    parts.iter().all(|part| {
        let found = rest.split_once(part);
        rest = found.map_or("", |(_, rest)| rest);
        found.is_some()
    })
}

/// Expect that the trace has the lines `wanted` in this order, each known by its parts.
#[track_caller]
fn expect_trace(wanted: &[&[&str]]) -> String {
    let trace = String::from_utf8_lossy(&read_file(TRACE)).into_owned();
    let mut lines = trace.lines();
    for parts in wanted {
        if !lines.any(|line| has(line, parts)) {
            libr9::eprintln!("{trace}no {parts:?}");
            expect(false, "a call is not in the trace");
        }
    }
    trace
}

/// A process stops before a call, which is not begun, and when it is done.  An `await` that is done
/// also shows what it gave, between its arguments.  Then the process goes on, and a call that isn't
/// traced shows nothing.  A child that it forks meanwhile stops at its own first
/// call.
fn check_the_stops() {
    let pid = child(libr9::RFFDG, || {
        loop {
            libr9::sleep(1);
            if let Some(libr9::Forked::Child) = libr9::rfork(libr9::RFPROC) {
                libr9::sleep(0);
                libr9::exits("");
            }
            _ = libr9::await_child(&mut [0; AWAIT_BUF_LEN]);
        }
    });
    expect_refused(pid, "startsyscall", "process not stopped");
    expect_sent(pid, "stop");
    while !process(pid, &mut [0; PROC_BUF_LEN]).is_some_and(|(_, state, _)| state == "Stopped") {
        libr9::sleep(1);
    }
    expect_sent(pid, "stop");
    expect(call_of(pid).is_empty(), "a process that isn't traced has a call");
    let mut forked = None;
    while forked.is_none() {
        expect_sent(pid, "startsyscall");
        expect_reason(pid, " syscall");
        let begun = call_of(pid);
        expect(has(&begun, &[&alloc::format!("{pid} ")]), "a call has another pid");
        expect(!begun.contains(" = "), "a call is done at its entry");
        expect_sent(pid, "startsyscall");
        expect_reason(pid, " syscall done");
        let done = call_of(pid);
        let shown = done.split_once(" = ").map_or("", |(call, _)| call);
        let mut words = shown.split_whitespace();
        if !begun.split_whitespace().all(|part| words.any(|word| word == part)) {
            libr9::eprintln!("begun: {begun}done: {done}");
            expect(false, "a call has changed");
        }
        let result = done.split_once(" = ").and_then(|(_, end)| end.split(' ').next());
        let result = result.and_then(|result| result.parse::<u64>().ok());
        if begun.contains(" rfork ") {
            forked = result;
        }
    }
    let own = forked.expect("a child");
    expect_sent(own, "waitstop");
    expect_reason(own, " syscall");
    expect(has(&call_of(own), &[" sleep ", " 0\n"]), "a child is not at its first call");
    expect_sent(own, "start");
    expect_sent(pid, "start");
    falls_asleep(pid);
    expect(call_of(pid).is_empty(), "a process that was started is still traced");
    expect_sent(pid, "kill");
    collect("killed");
}

/// A process that is killed before a call doesn't do it.
fn check_a_kill() {
    write_file(DATA, b"left");
    let pid = child(libr9::RFFDG, || {
        loop {
            libr9::sleep(1);
            _ = libr9::remove(DATA);
        }
    });
    expect_sent(pid, "stop");
    while !process(pid, &mut [0; PROC_BUF_LEN]).is_some_and(|(_, state, _)| state == "Stopped") {
        libr9::sleep(1);
    }
    expect_sent(pid, "stop");
    write_file(DATA, b"left");
    while !(call_of(pid).contains(" remove ") && !call_of(pid).contains(" = ")) {
        expect_sent(pid, "startsyscall");
    }
    expect(has(&call_of(pid), &[" remove ", "\"/tmp/traced\"\n"]), "a path is not shown");
    expect_sent(pid, "kill");
    collect("killed");
    expect(read_file(DATA) == b"left", "a process did a call after it was killed");
}

/// The trace of a program has its calls with their results, and the program does what it does
/// without it.
fn check_a_program() {
    capture("/boot/bin/ratrace", &["-o", TRACE, "/boot/bin/cat", DATA], b"")
        .expect_ok("one\ntwo\n");
    let trace = expect_trace(&[
        &[" cat open 0x", " \"/tmp/traced\" 0x0 = ", " \"\" "],
        &[" cat pread 0x", " \"one\\ntwo\\n\" ", " -1 = 8 \"\" "],
        &[" cat pwrite 0x", " 1 0x", " \"one\\ntwo\\n\" 8 -1 = 8 \"\" "],
        &[" cat pread 0x", " \"\" ", " -1 = 0 \"\" "],
        &[" cat exitsall 0x"],
    ]);
    let is_timed = trace.lines().filter(|line| line.contains(" = ")).all(|line| {
        let mut numbers = line.rsplit(' ').map(|word| word.parse::<u64>().unwrap_or(0));
        let (ended, started) = (numbers.next(), numbers.next());
        started > Some(0) && ended >= started
    });
    expect(is_timed, "a call ended before it began");

    let ran = capture("/boot/bin/ratrace", &["-o", TRACE, "/boot/bin/cat", "/tmp/none"], b"");
    ran.expect_error(
        &ran.output,
        &ran.errors,
        &capture("/boot/bin/cat", &["/tmp/none"], b"").status,
    );
    expect_trace(&[&[" cat open 0x", " \"/tmp/none\" 0x0 = -1 \"", "\" "]]);
}

/// The children of a program are traced, through an exec too, whose path is shown.
fn check_the_children() {
    let command = "/boot/bin/echo a | /boot/bin/cat";
    capture("/boot/bin/ratrace", &["-o", TRACE, "/boot/bin/rc", "-c", command], b"")
        .expect_ok("a\n");
    expect_trace(&[
        &[" exec 0x", " \"/boot/bin/echo\" 0x", " = "],
        &[" echo pwrite ", " \"a\\n\" 2 "],
    ]);
    expect_trace(&[&[" exec 0x", " \"/boot/bin/cat\" 0x", " = "], &[" cat pread ", " \"a\\n\" "]]);
    let trace = expect_trace(&[&[" rc rfork ", " = "], &[" rc await ", " = "]]);
    let mut pids: Vec<&str> = trace.lines().filter_map(|line| line.split(' ').next()).collect();
    pids.sort_unstable();
    pids.dedup();
    expect(pids.len() == 3, "not every process is in the trace");
}

/// The status of a program is that of `ratrace`, also when it can't be run or crashes.
fn check_the_ends() {
    let status = |args: &[&str]| capture("/boot/bin/ratrace", args, b"").status;
    expect(status(&["-o", TRACE, "/boot/bin/test", "a", "=", "b"]) == "false", "a status is lost");
    expect(!status(&["-o", TRACE, "/tmp/none"]).is_empty(), "a program that isn't there ran");
    expect(
        !status(&["-o", TRACE, "999999999"]).is_empty(),
        "a process that isn't there was traced",
    );
}

/// A process that runs is joined, and goes on when its tracer is interrupted.  The call that
/// it is in then is shown until it is done.
fn check_a_running_process() {
    let pid = child(libr9::RFFDG, || {
        loop {
            libr9::sleep(1);
        }
    });
    let tracer = join(pid);
    wait_for_lines(TURNS);
    interrupt(tracer);
    collect("");
    expect_trace(&[&[&alloc::format!("{pid} "), " sleep 0x", " 1 = 0 \"\" "]]);
    expect(falls_asleep(pid), "the process ended with its trace");
    while !call_of(pid).is_empty() {
        libr9::sleep(1);
    }
    expect_sent(pid, "kill");
    collect("killed");
}

/// Have a child trace the process `pid`, in a note group of its own, into a new file.
fn join(pid: u64) -> u64 {
    write_file(TRACE, b"");
    child(libr9::RFFDG | libr9::RFNOTEG, || {
        libr9::exec("/boot/bin/ratrace", &["-o", TRACE, &alloc::format!("{pid}")]);
    })
}

/// Wait until the trace has `count` lines.
fn wait_for_lines(count: usize) {
    while read_file(TRACE).iter().filter(|&&byte| byte == b'\n').count() < count {
        libr9::sleep(1);
    }
}

fn interrupt(pid: u64) {
    let note = libr9::File::open(&alloc::format!("/proc/{pid}/note"), libr9::OWRITE);
    expect(note.and_then(|note| note.write(b"interrupt")).is_ok(), "the note was not sent");
}

/// Whether a process is stopped.
fn is_any_stopped() -> bool {
    let all = libr9::processes().unwrap_or_default();
    all.iter().any(|process| process.state == "Stopped")
}

/// Those that trace the children end with them.
fn check_many_children() {
    let turns = "x ".repeat(CHILDREN);
    let command = alloc::format!("for(i in {turns}) /boot/bin/test a '=' a");
    capture("/boot/bin/ratrace", &["-o", TRACE, "/boot/bin/rc", "-c", &command], b"").expect_ok("");
    let trace = String::from_utf8_lossy(&read_file(TRACE)).into_owned();
    let ends = trace.lines().filter(|line| line.contains(" test exitsall 0x")).count();
    expect(ends == CHILDREN, "a child is not in the trace to its end");
}

/// An interrupt ends the trace also when the process stays in its call, which goes on.
fn check_a_long_call() {
    let pid = child(libr9::RFFDG, || _ = libr9::sleep(60 * 60 * 1000));
    falls_asleep(pid);
    let tracer = join(pid);
    while !read_file(&alloc::format!("/proc/{pid}/ctl")).ends_with(b" pending\n") {
        libr9::sleep(1);
    }
    falls_asleep(tracer);
    interrupt(tracer);
    collect("");
    expect_reason(pid, "");
    expect(falls_asleep(pid), "the call was interrupted");
    expect_sent(pid, "kill");
    collect("killed");
}

/// A program goes on, untraced, when nobody reads the trace.
fn check_a_closed_pipe() {
    let Ok((reader, writer)) = libr9::File::pipe() else { return expect(false, "no pipe") };
    child(libr9::RFFDG, || {
        _ = writer.dup_to(2);
        _ = reader.close();
        _ = writer.close();
        libr9::exec("/boot/bin/ratrace", &["/boot/bin/cp", DATA, COPY]);
    });
    _ = libr9::await_child(&mut [0; AWAIT_BUF_LEN]);
    expect(!is_any_stopped(), "a program is left stopped without its trace");
    expect(read_file(COPY) == read_file(DATA), "a program did nothing without its trace");
}

/// No child is left stopped when the trace ends while the process forks.
fn check_the_forks() {
    for turn in 0..JOINS {
        let pid = child(libr9::RFFDG, || {
            loop {
                if let Some(libr9::Forked::Child) = libr9::rfork(libr9::RFPROC) {
                    libr9::exits("");
                }
                _ = libr9::await_child(&mut [0; AWAIT_BUF_LEN]);
            }
        });
        let tracer = join(pid);
        wait_for_lines(1);
        libr9::sleep(turn);
        interrupt(tracer);
        collect("");
        while is_any_stopped() {
            libr9::sleep(1);
        }
        expect_sent(pid, "kill");
        collect("killed");
    }
}

/// A process that is stopped at the end of a call is joined at its next one.
fn check_a_done_call() {
    let pid = child(libr9::RFFDG, || {
        loop {
            libr9::sleep(1);
        }
    });
    expect_sent(pid, "stop");
    while !process(pid, &mut [0; PROC_BUF_LEN]).is_some_and(|(_, state, _)| state == "Stopped") {
        libr9::sleep(1);
    }
    expect_sent(pid, "stop");
    expect_sent(pid, "startsyscall");
    expect_sent(pid, "startsyscall");
    let tracer = join(pid);
    wait_for_lines(TURNS);
    interrupt(tracer);
    collect("");
    let trace = String::from_utf8_lossy(&read_file(TRACE)).into_owned();
    let without = trace.lines().filter(|line| !line.contains(" = ")).count();
    expect(without <= 1, "a call that is done has no result in the trace");
    expect_sent(pid, "kill");
    collect("killed");
}
