//! The checks of notes: what a handler sees and does, what the program finds after it,
//! and what a program without one ends with.

use super::interrupt::{self, wait_asleep};
use super::*;

/// How long a sleep or an alarm that must not come to its end is: an hour.
const LONG_MS: u64 = 60 * 60 * 1000;

/// How soon an alarm that is waited for goes off.
const SOON_MS: u64 = 20;

/// The notes a child has counted.
static COUNT: AtomicU64 = AtomicU64::new(0);

/// The descriptors a handler reads and writes.
static HANDLER_READS: AtomicU64 = AtomicU64::new(BAD_FD);
static HANDLER_WRITES: AtomicU64 = AtomicU64::new(BAD_FD);

/// Whether this process is the one that runs the checks, or a child that has not said otherwise.
static IS_FIRST: AtomicBool = AtomicBool::new(true);

/// Have selftest go on whatever note it gets but an interrupt, by which the user stops it.
/// The children it forks here end for any note but that of a closed pipe.
pub fn go_on() {
    let ignore = |note: &str| {
        IS_FIRST.load(Ordering::Relaxed) && note != "interrupt" || note == libr9::NOTE_CLOSED_PIPE
    };
    expect(libr9::on_note(ignore), "no room for a handler");
}

/// A child, made with `flags`, that does `blocks`, which must not return.
pub(super) fn child(flags: u64, blocks: impl FnOnce()) -> u64 {
    interrupt::child(flags, || {
        IS_FIRST.store(false, Ordering::Relaxed);
        blocks()
    })
}

/// Run every check.  The pid of selftest is `own`.
pub fn check(own: u64) {
    check_running();
    check_read();
    check_uncaught();
    check_alarm();
    check_group();
    check_default();
    check_held();
    check_exits();
    check_wrong_handlers();
    check_closed_pipe();
    check_kill();
    check_own_note();
    check_write_goes_on();
    check_init(own);
}

/// End the program, saying that `what` went wrong, unless `is_right`.
fn expect(is_right: bool, what: &str) {
    if !is_right {
        libr9::eprintln!("selftest: notes: {what}: {}", libr9::last_error());
        libr9::exits("selftest: a check of notes failed");
    }
}

/// Send `note` by writing it to the `file` of the process `pid`.
pub(super) fn send(pid: u64, file: &str, note: &str) {
    let path = alloc::format!("/proc/{pid}/{file}");
    let sent = libr9::File::open(&path, libr9::OWRITE).and_then(|f| f.write(note.as_bytes()));
    expect(sent.is_ok(), "a note was not sent");
}

/// Wait for a child, which must end with `status`.
pub(super) fn collect(status: &str) {
    let ended = wait_status();
    if ended != status {
        libr9::eprintln!("selftest: notes: {ended:?} and not {status:?}");
        libr9::exits("selftest: a check of notes failed")
    }
}

/// Wait for a child, and give the status with which it ended.
pub(super) fn wait_status() -> String {
    loop {
        match libr9::wait() {
            Ok(ended) => return ended.status,
            Err(err) if err == "interrupted" => {}
            Err(_) => libr9::exits("selftest: no child ended"),
        }
    }
}

/// Two connected descriptors.
fn pipe() -> (u64, u64) {
    libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: a pipe was not made"))
}

fn close(ends: (u64, u64)) {
    expect(libr9::close(ends.0) && libr9::close(ends.1), "a close failed");
}

/// Handle the note `count` by counting it.
fn count(note: &str) -> bool {
    let is_it = note == "count";
    COUNT.fetch_add(is_it.into(), Ordering::Relaxed);
    is_it
}

/// Read a byte from a pipe nobody writes to, in a process with descriptors of its own.
fn block() {
    let (r, _) = pipe();
    let _ = libr9::read(r, &mut [0]);
}

/// A child that never makes a call gets its note, and goes on with what it was doing.
fn check_running() {
    let (r, w) = pipe();
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(count) && libr9::write_all(w, b"r"), "a child did not start");
        let (mut turns, mut sum) = (0u64, 0u64);
        while COUNT.load(Ordering::Relaxed) < 2 {
            turns = turns.wrapping_add(1);
            sum = sum.wrapping_add(black_box(turns));
        }
        let is_whole = match turns % 2 {
            0 => sum == (turns / 2).wrapping_mul(turns.wrapping_add(1)),
            _ => sum == turns.wrapping_mul(turns.div_ceil(2)),
        };
        libr9::exits(if is_whole { "counted" } else { "miscounted" })
    });
    expect(libr9::read(r, &mut [0]) == Some(1), "a child did not say that it runs");
    send(pid, "note", "count");
    send(pid, "note", "count");
    collect("counted");
    close((r, w));
    libr9::println!("notes: running ok");
}

/// A read that a note interrupts fails and has taken nothing, and the next works.
fn check_read() {
    let (r, w) = pipe();
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(count), "a child did not start");
        let mut byte = [0];
        let is_cut = libr9::read(r, &mut byte).is_none() && last_error_is("interrupted");
        expect(is_cut && COUNT.load(Ordering::Relaxed) == 1, "a read was not interrupted");
        expect(libr9::read(r, &mut byte) == Some(1) && byte == *b"x", "a second read failed");
        libr9::exits("fed")
    });
    wait_asleep(pid);
    send(pid, "note", "count");
    expect(libr9::write_all(w, b"x"), "a pipe was not written");
    collect("fed");
    close((r, w));
    libr9::println!("notes: read ok");
}

/// A child that handles no notes ends with the one it gets.
fn check_uncaught() {
    let pid = child(libr9::RFFDG, || {
        libr9::notify(None);
        block();
    });
    wait_asleep(pid);
    send(pid, "note", "hangup");
    collect("hangup");
    libr9::println!("notes: uncaught ok");
}

/// An alarm ends a sleep, and the program without a handler.  A new one takes the place
/// of the old, which says what it had left.
fn check_alarm() {
    child(libr9::RFFDG, || {
        expect(libr9::on_note(|note| note == "alarm"), "a child did not start");
        expect(libr9::alarm(LONG_MS) == 0, "there was an alarm");
        let left = libr9::alarm(SOON_MS);
        expect(left > 0 && left <= LONG_MS, "an alarm had the wrong time left");
        let is_cut = !libr9::sleep(LONG_MS) && last_error_is("interrupted");
        expect(is_cut && libr9::alarm(0) == 0, "an alarm did not go off");
        libr9::notify(None);
        libr9::alarm(SOON_MS);
        libr9::sleep(LONG_MS);
    });
    collect("alarm");
    libr9::println!("notes: alarm ok");
}

/// A note to a group gets to all that are in it but the one that sends it, and to
/// nobody else.
fn check_group() {
    child(libr9::RFFDG, || {
        expect(libr9::new_note_group().is_ok(), "no new note group was made");
        libr9::notify(None);
        let pids = [(); 2].map(|_| child(libr9::RFFDG, block));
        pids.into_iter().for_each(wait_asleep);
        send(pids[0], "notepg", "hangup");
        collect("hangup");
        collect("hangup");
        libr9::exits("left")
    });
    collect("left");
    libr9::println!("notes: group ok");
}

/// A note that no handler deals with ends the program.
fn check_default() {
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(count), "a child did not start");
        block();
    });
    wait_asleep(pid);
    send(pid, "note", "interrupt");
    collect("interrupt");
    libr9::println!("notes: default ok");
}

/// Say that `first` is being handled, wait to be let go on, and count: the first note
/// is a one and the second a two.
fn hold(note: &str) -> bool {
    let is_first = note == "first";
    if is_first {
        let is_told = libr9::write_all(HANDLER_WRITES.load(Ordering::Relaxed), b"h");
        let mut byte = [0];
        if !is_told || libr9::read(HANDLER_READS.load(Ordering::Relaxed), &mut byte) != Some(1) {
            libr9::exits("a handler was interrupted");
        }
    }
    let seen = COUNT.load(Ordering::Relaxed);
    COUNT.store(seen * 10 + if is_first { 1 } else { 2 }, Ordering::Relaxed);
    true
}

/// A note that comes while a handler sleeps does not end the sleep, and is handled when
/// that handler is done.  The error string is that of the interrupted call again.
fn check_held() {
    let (told, go_on) = (pipe(), pipe());
    HANDLER_WRITES.store(told.1, Ordering::Relaxed);
    HANDLER_READS.store(go_on.0, Ordering::Relaxed);
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(hold), "a child did not start");
        block();
        expect(last_error_is("interrupted"), "the error of a call was lost");
        let seen = COUNT.load(Ordering::Relaxed);
        libr9::exits(if seen == 12 { "in order" } else { "out of order" })
    });
    wait_asleep(pid);
    send(pid, "note", "first");
    expect(libr9::read(told.0, &mut [0]) == Some(1), "a handler did not start");
    wait_asleep(pid);
    send(pid, "note", "second");
    expect(libr9::write_all(go_on.1, b"g"), "a handler was not let go on");
    collect("in order");
    close(told);
    close(go_on);
    libr9::println!("notes: held ok");
}

/// A handler that ends the program has what is buffered written, but not when it comes
/// in the middle of a write of that.
fn check_exits() {
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(|_| libr9::exits("handled")), "a child did not start");
        let (r, _) = pipe();
        let mut out = libr9::Output::stdout();
        writeln!(out, "notes: written by the exit of a handler");
        let _ = libr9::read(r, &mut [0]);
    });
    wait_asleep(pid);
    send(pid, "note", "count");
    collect("handled");

    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(|_| libr9::exits("handled")), "a child did not start");
        let (_, w) = pipe();
        expect(libr9::dup(w, 1) == Some(1), "a descriptor was not copied");
        let mut out = libr9::Output::stdout();
        loop {
            writeln!(out, "a line that fills a pipe nobody reads");
        }
    });
    wait_asleep(pid);
    send(pid, "note", "count");
    collect("handled");
    libr9::println!("notes: exits ok");
}

/// A handler that allocates and one at a bad address each end the program, and nothing
/// else.
fn check_wrong_handlers() {
    let pid = child(libr9::RFFDG, || {
        let allocates = |_: &str| black_box(Vec::<u8>::with_capacity(100)).is_empty();
        expect(libr9::on_note(allocates), "a child did not start");
        block();
    });
    wait_asleep(pid);
    send(pid, "note", "count");
    collect("cannot allocate or free");

    let pid = child(libr9::RFFDG, || {
        // SAFETY: the kernel enters the address in user mode, where it faults, which is
        // the check.
        let nowhere =
            unsafe { core::mem::transmute::<usize, extern "C" fn(*const u8, usize) -> !>(4) };
        libr9::notify(Some(nowhere));
        block();
    });
    wait_asleep(pid);
    send(pid, "note", "count");
    let ended = libr9::wait();
    expect(ended.is_ok_and(|ended| ended.status.starts_with("fault: ")), "a bad handler ran");
    libr9::println!("notes: wrong handlers ok");
}

/// A write to a pipe nobody reads ends a program that does not handle the note.
fn check_closed_pipe() {
    let (r, w) = pipe();
    expect(libr9::close(r), "a close failed");
    child(libr9::RFFDG, || {
        libr9::notify(None);
        let _ = libr9::write(w, b"x");
    });
    collect(libr9::NOTE_CLOSED_PIPE);
    expect(libr9::write(w, b"x").is_none() && libr9::close(w), "a handled note was fatal");
    libr9::println!("notes: closed pipe ok");
}

/// The command sends a note.
fn check_kill() {
    let pid = child(libr9::RFFDG, || {
        libr9::notify(None);
        block();
    });
    wait_asleep(pid);
    child(libr9::RFFDG, || {
        libr9::exec("/boot/bin/kill", &["-n", "hangup", &alloc::format!("{pid}")])
    });
    let mut statuses = [(); 2].map(|_| libr9::wait().map(|ended| ended.status).unwrap_or_default());
    statuses.sort();
    expect(statuses == ["", "hangup"], "kill did not send its note");
    libr9::println!("notes: kill ok");
}

/// A handler that writes to a closed pipe, which sends the note it handles, ends the
/// program and is not called again.
fn check_own_note() {
    let (r, w) = pipe();
    expect(libr9::close(r), "a close failed");
    HANDLER_WRITES.store(w, Ordering::Relaxed);
    child(libr9::RFFDG, || {
        let write = |_: &str| libr9::write(HANDLER_WRITES.load(Ordering::Relaxed), b"x").is_none();
        expect(libr9::on_note(write), "a child did not start");
        write("");
    });
    collect(libr9::NOTE_CLOSED_PIPE);
    expect(libr9::close(w), "a close failed");
    libr9::println!("notes: own note in a handler ok");
}

/// How many bytes are written to a pipe that has room for a few of them.
const LONG_WRITE: usize = 40_000;

/// Handled notes in the middle of buffered writes lose and repeat no byte of them.
fn check_write_goes_on() {
    let (r, w) = pipe();
    let nth = |i: usize| (i % 251) as u8;
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(count), "a child did not start");
        let mut out = libr9::Output::new(libr9::File::from_fd(w));
        (0..LONG_WRITE).for_each(|i| out.write(&[nth(i)]));
        drop(out);
        libr9::exits(if COUNT.load(Ordering::Relaxed) == 3 { "written" } else { "miscounted" })
    });
    expect(libr9::close(w), "a close failed");
    for _ in 0..3 {
        wait_asleep(pid);
        send(pid, "note", "count");
    }
    let (mut got, mut buf) = (0, [0; 512]);
    while let Some(len @ 1..) = libr9::read(r, &mut buf) {
        expect(buf[..len].iter().enumerate().all(|(i, &b)| b == nth(got + i)), "a byte is wrong");
        got += len;
    }
    expect(got == LONG_WRITE && libr9::close(r), "a write was not whole");
    collect("written");
    libr9::println!("notes: write goes on ok");
}

/// A stray note does not end selftest, whose pid is `own`.
fn check_init(own: u64) {
    child(libr9::RFFDG, || {
        send(own, "note", "stray");
        libr9::exits("sent")
    });
    collect("sent");
    libr9::println!("notes: selftest goes on ok");
}
