//! The checks of the messages that stop a process for a debugger and have it go on.

use core::arch::asm;

use super::harness::expect;
use super::inspect::{FIRST, PC, SP, is_in, open, registers, segments};
use super::interrupt::{child, wait_asleep};
use super::notes::collect;
use super::*;

/// How often the loop is stopped.
const STOPS: usize = 5;

/// The errors of a message to a process that does as it likes, or that others stop and start.
const REFUSED: [&str; 3] = ["process not stopped", "process does not exist", "in use"];

/// The processes in [`stress`] that have children, how many each has, one after the other, and the
/// processes that stop those.
const PARENTS: usize = 3;
const ROUNDS: u64 = 8;
const STOPPERS: usize = 3;

/// Run every check but the stress.
pub fn check() {
    check_a_loop();
    check_a_sleeper();
    check_a_note();
    check_an_exec();
    libr9::println!("stops: ok");
}

/// Send `message` to the process `pid`, and give the error if there is one.
fn send(pid: u64, message: &str) -> Result<(), String> {
    let written = libr9::open(&alloc::format!("/proc/{pid}/ctl"), libr9::OWRITE).map(|fd| {
        let is_written = libr9::write_all(fd, message.as_bytes());
        let err = last_error();
        _ = libr9::close(fd);
        if is_written { Ok(()) } else { Err(err) }
    });
    written.unwrap_or_else(|| Err(last_error()))
}

pub(super) fn last_error() -> String {
    libr9::errstr(&mut [0; ERR_BUF_LEN]).unwrap_or("").into()
}

#[track_caller]
pub(super) fn expect_sent(pid: u64, message: &str) {
    if let Err(err) = send(pid, message) {
        libr9::eprintln!("selftest: stops: {message}: {err}");
        expect(false, "a message was refused");
    }
}

#[track_caller]
pub(super) fn expect_refused(pid: u64, message: &str, err: &str) {
    expect(send(pid, message).is_err_and(|found| found == err), "a message was not refused");
}

/// Expect the `ctl` of the process `pid` to give its number and `reason`.
#[track_caller]
pub(super) fn expect_reason(pid: u64, reason: &str) {
    let mut buf = [0; 200];
    let len = libr9::pread(open(pid, "ctl").fd(), &mut buf, 0).unwrap_or(0);
    let is_right = buf[..len] == *alloc::format!("{pid}{reason}\n").as_bytes();
    expect(is_right, "a process has another reason to be stopped");
}

/// Count for ever in x9, and add up the counts in x10.
fn count() -> ! {
    // SAFETY: the loop changes the two registers and nothing else, and never ends.
    unsafe {
        asm!(
            "2:",
            "add x9, x9, #1",
            "add x10, x10, x9",
            "b 2b",
            in("x9") 0,
            in("x10") 0,
            options(noreturn, nomem, nostack)
        )
    };
}

/// A program that never makes a call is stopped at any place in it, stays there, and goes on with
/// all that it had.  The sum of the counts is right wherever that is, but for the count that is
/// not in it yet.
fn check_a_loop() {
    let pid = child(0, || count());
    let (mut before, mut stops) = (0, 0);
    while stops < STOPS {
        expect_sent(pid, "stop");
        expect_reason(pid, " stop");
        let state = libr9::process(pid).ok().flatten().map(|found| found.state);
        expect(state.is_some_and(|state| state == "Stopped"), "it is in another state");
        let found = registers(pid);
        let (counted, sum) = (found[FIRST], found[FIRST + 1]);
        if counted > before && is_in(&segments(pid), "Text", found[PC]) {
            let whole = |n: u64| (u128::from(n) * (u128::from(n) + 1) / 2) as u64;
            let is_right = sum == whole(counted) || sum == whole(counted - 1);
            if is_right {
                libr9::sleep(1);
                expect(registers(pid) == found, "a stopped process went on");
                (before, stops) = (counted, stops + 1);
            } else {
                expect(before == 0, "a loop has another sum");
            }
        }
        expect_sent(pid, "start");
        expect_refused(pid, "startstop", "process not stopped");
        libr9::sleep(1);
    }
    expect_sent(pid, "stop");
    expect_sent(pid, "kill");
    collect("killed");
}

/// A child that sleeps in a call is not woken, and a stop is taken back.  While one waits, a
/// second is refused, until the first has been killed.
fn check_a_sleeper() {
    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    let pid = child(0, || {
        expect(libr9::read(r, &mut [0; 1]) == Some(1), "a stop ended a call");
        libr9::exits("")
    });
    wait_asleep(pid);
    let waiter = child(libr9::RFFDG, || _ = send(pid, "waitstop"));
    wait_asleep(waiter);
    for message in ["waitstop", "stop"] {
        expect_refused(pid, message, "in use");
    }
    expect_reason(pid, "");
    expect_sent(waiter, "kill");
    collect("killed");

    expect_sent(pid, "stop");
    expect_reason(pid, " pending");
    expect_sent(pid, "start");
    expect_reason(pid, "");
    expect_refused(pid, "start", "process not stopped");
    expect(libr9::write_all(w, b"x"), "a pipe was not written");
    collect("");
    expect(libr9::close(r) && libr9::close(w), "a pipe was not closed");
}

/// A note ends the sleep of a child, which then stops as it was asked to.  While somebody waits
/// it stops once more for the note, and that ends it after the next start.
fn check_a_note() {
    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    let pid = child(0, || {
        libr9::notify(None);
        let _ = libr9::read(r, &mut [0; 1]);
    });
    wait_asleep(pid);
    expect_sent(pid, "stop");
    let note = libr9::File::open(&alloc::format!("/proc/{pid}/note"), libr9::OWRITE);
    expect(note.is_ok_and(|note| note.write(b"look here").is_ok()), "a note was not sent");
    expect_sent(pid, "waitstop");
    loop {
        let state = libr9::process(pid).ok().flatten().map(|found| found.state);
        if state.is_some_and(|state| state == "Stopped") {
            break;
        }
        libr9::sleep(1);
    }
    expect_reason(pid, " stop");
    expect_sent(pid, "startstop");
    expect_reason(pid, " note look here");
    expect_refused(pid, "startstop", "process does not exist");
    collect("look here");
    expect(libr9::close(r) && libr9::close(w), "a pipe was not closed");
}

/// A child of one that hangs after an exec does so too, before the first instruction: it has its
/// arguments, and nothing else, in its registers.
fn check_an_exec() {
    let parent = child(0, || {
        let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
        expect_sent(own, "hang");
        child(0, || {
            libr9::exec("/boot/bin/test", &["a", "=", "a"]);
        });
        expect_sent(own, "nohang");
        collect("");
        libr9::exits("")
    });
    let pid = loop {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        if let Some(found) = processes.iter().find(|process| process.parent == parent) {
            break found.pid;
        }
        libr9::sleep(1);
    };
    expect_sent(pid, "waitstop");
    expect_reason(pid, " hang");
    let (found, segments) = (registers(pid), segments(pid));
    let is_new = found[0] == 4 && found[1] > found[SP] && found[2..SP].iter().all(|&x| x == 0);
    let is_on_stack = [1, SP].iter().all(|&i| is_in(&segments, "Stack", found[i]));
    let is_there = is_in(&segments, "Text", found[PC]) && is_on_stack;
    expect(is_new && is_there, "a new program has other registers");
    expect_sent(pid, "start");
    collect("");
}

/// Processes that stop and start others, and send them notes and kill them, while those compute,
/// sleep, exec and end.  A message fails only for a reason there is, and all of them end.
pub fn stress() {
    let parents: [u64; PARENTS] = core::array::from_fn(|parent| {
        child(0, || {
            (0..ROUNDS).for_each(|round| live(parent as u64 * 100 + round));
            libr9::exits("")
        })
    });
    for own in 0..STOPPERS + 1 {
        child(0, || {
            until_gone(&parents, |pid, turn| match own {
                STOPPERS => _ = may_send(pid, "start"),
                _ => bother(pid, turn + own),
            });
            libr9::exits("")
        });
    }
    (0..PARENTS + STOPPERS + 1).for_each(|_| collect(""));
}

/// Have a child that computes, sleeps, and goes on as another program, unless it is ended.
fn live(own: u64) {
    child(libr9::RFFDG, || {
        libr9::notify(None);
        for turn in 0..own % 5 * 100_000 {
            core::hint::black_box(turn);
        }
        libr9::sleep(own % 4);
        libr9::exec("/boot/bin/test", &["a", "=", "a"]);
        libr9::exits("no exec")
    });
    let mut buf = [0; AWAIT_BUF_LEN];
    let ended = libr9::await_child(&mut buf);
    let is_known = |msg| ["", "killed", "poke"].iter().any(|status| exited_with(msg, status));
    expect(ended.is_some_and(is_known), "a stopped process ended otherwise");
}

/// Call `f` with each child of `parents` and a number that grows, until `parents` have ended.
pub(super) fn until_gone(parents: &[u64], mut f: impl FnMut(u64, usize)) {
    let mut turn = 0;
    loop {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        for process in processes.iter().filter(|process| parents.contains(&process.parent)) {
            turn += 1;
            f(process.pid, turn);
        }
        if !processes.iter().any(|process| parents.contains(&process.pid)) {
            return;
        }
        libr9::sleep(1);
    }
}

/// Send one of the messages to the process `pid`, or a note.  One that was stopped is looked at.
fn bother(pid: u64, turn: usize) {
    const MESSAGES: [&str; 11] = [
        "stop",
        "startsyscall",
        "waitstop",
        "startsyscall",
        "stop",
        "startstop",
        "hang",
        "startsyscall",
        "stop",
        "nohang",
        "startsyscall",
    ];
    match turn % 13 {
        11 => _ = may_send(pid, "kill"),
        12 => {
            if let Some(fd) = libr9::open(&alloc::format!("/proc/{pid}/note"), libr9::OWRITE) {
                _ = libr9::write_all(fd, b"poke");
                _ = libr9::close(fd);
            }
        }
        turn => {
            if may_send(pid, MESSAGES[turn % MESSAGES.len()])
                && let Some(fd) = libr9::open(&alloc::format!("/proc/{pid}/regs"), libr9::OREAD)
            {
                _ = libr9::pread(fd, &mut [0; 272], 0);
                _ = libr9::close(fd);
            }
        }
    }
}

/// Send `message` to the process `pid`, which may be refused, and return whether it was not.
#[track_caller]
pub(super) fn may_send(pid: u64, message: &str) -> bool {
    match send(pid, message) {
        Ok(()) => true,
        Err(err) if REFUSED.contains(&err.as_str()) => false,
        Err(err) => {
            libr9::eprintln!("selftest: stops: {message}: {err}");
            expect(false, "a message failed");
            false
        }
    }
}
