//! The checks of a process that goes on for one instruction at a time.

use core::arch::global_asm;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use super::breaks::{brk, expect_written, memory, set_registers};
use super::harness::{Ran, capture, expect};
use super::inspect::{PC, SP, registers};
use super::interrupt::child;
use super::notes::collect;
use super::stops::{expect_reason, expect_refused, expect_sent};

/// How many instructions are done one by one.  That takes longer than a tick of the clock.
const STEPS: usize = 2000;

/// The numbers of the system calls.
const SLEEP: u64 = 4;
const EXEC: u64 = 17;
const PREAD: u64 = 8;

/// The argument for [`meet`], how many threads that has, and how often each comes to the breakpoint.
pub const MEET: &str = "meet";
const MEETERS: usize = 2;
const MEETINGS: usize = 25;

/// What else these do: each thread runs another program after its last, or has a fault.
const LEAVE: &str = "leave";
const FEED: &str = "feed";
const FAULT: &str = "fault";

/// The argument for [`turn`].
pub const TURN: &str = "turn";

/// Whether each is to do so.
static IS_TO_LEAVE: AtomicBool = AtomicBool::new(false);
static IS_TO_FAULT: AtomicBool = AtomicBool::new(false);

/// How many of those have done all, and how often they came there.
static HAVE_MET: AtomicUsize = AtomicUsize::new(0);
static MET: AtomicUsize = AtomicUsize::new(0);

/// What [`steps_atomic`] counts.
static COUNT: AtomicU64 = AtomicU64::new(0);

/// How many bytes a thread reads that another one writes.
const FED: usize = 5;

/// Whether the process that waits for it is to go on.
static MAY_CALL: AtomicU64 = AtomicU64::new(0);

global_asm!(
    r#".pushsection .text.steps, "ax", %progbits"#,
    ".balign 4",
    ".globl steps_walk",
    ".type steps_walk, %function",
    "steps_walk:",
    "add x9, x9, #1",
    "mov x0, #1",
    "mov x8, #{sleep}",
    "svc #0",
    "b steps_walk",
    ".size steps_walk, . - steps_walk",
    ".globl steps_call",
    ".type steps_call, %function",
    "steps_call:",
    "svc #0",
    "ret",
    ".size steps_call, . - steps_call",
    ".globl steps_atomic",
    ".type steps_atomic, %function",
    "steps_atomic:",
    "ldxr x9, [x0]",
    "add x9, x9, #1",
    "stxr w10, x9, [x0]",
    "cbnz w10, steps_atomic",
    "b steps_atomic",
    ".size steps_atomic, . - steps_atomic",
    ".globl steps_met",
    ".type steps_met, %function",
    "steps_met:",
    "mov x8, #{sleep}",
    "svc #0",
    "ret",
    ".size steps_met, . - steps_met",
    ".popsection",
    sleep = const SLEEP,
);

unsafe extern "C" {
    /// Count in x9 and sleep, for ever.
    fn steps_walk() -> !;
    /// Add to `count` in one piece, for ever.
    fn steps_atomic(count: *mut u64) -> !;
    /// Sleep for so many milliseconds.
    fn steps_met(time: u64);
    /// Do a system call, whose number is in x8.
    fn steps_call();
}

/// Run every check.
pub fn check() {
    check_a_walk();
    check_a_note();
    check_an_exec();
    libr9::println!("steps: ok");
    check_a_program();
    check_an_atomic();
    check_threads();
    check_the_errors();
    check_another_user();
    check_a_kill_beside_another();
    libr9::println!("db: ok");
}

/// Run `db` with `args` and the commands `input`.
fn db(args: &[&str], input: &str) -> Ran {
    capture("/boot/bin/db", args, input.as_bytes())
}

/// Expect that `ran` printed the lines `wanted`, `*` for any, and nothing else.
#[track_caller]
fn expect_lines(ran: &Ran, wanted: &[&str]) {
    let is_line = |(found, wanted): (&str, &&str)| match wanted.split_once('*') {
        Some((start, end)) => found.starts_with(start) && found.ends_with(end),
        None => found == *wanted,
    };
    let is_right = ran.output.lines().count() == wanted.len()
        && ran.output.lines().zip(wanted).all(is_line)
        && ran.errors.is_empty()
        && ran.status.is_empty();
    if !is_right {
        libr9::eprintln!("{}{}{}", ran.output, ran.errors, ran.status);
    }
    expect(is_right, "db printed something else");
}

/// A program is stopped before its first instruction, at a breakpoint by its name, and after a
/// step from there, and then runs to its end, whose status is told.
fn check_a_program() {
    let commands = "break main\ncont\nstep\nstack\ndelete main\nbreak\ncont\nregs\n";
    let ran = db(&["/boot/bin/test", "a", "=", "a"], commands);
    let started = ["hang: _start+0x0", "break main+0x0", "breakpoint: main+0x0"];
    let stepped = ["step: main+0x4", "    main+0x4", "    _start+*", "* ended"];
    expect_lines(&ran, &[&started[..], &stepped].concat());
    let has_place = ran.output.contains(" perhaps user/libr9/src/lib.rs:");
    expect(has_place, "db didn't show the line of a call");
    let ran = db(&["/boot/bin/test", "a", "=", "b"], "cont\n");
    expect_lines(&ran, &["hang: _start+0x0", "* ended: false"]);
    let ran = db(&["/boot/bin/test", "a", "=", "a"], "kill\n");
    expect_lines(&ran, &["hang: _start+0x0"]);

    let commands = "break main\ncont\ncont\nstack\nkill\n";
    let ran = db(&["/boot/bin/chello", "abort"], commands);
    let has = |ran: &Ran, parts: &[&str]| {
        let has_all = parts.iter().all(|part| ran.output.contains(part));
        if !has_all {
            libr9::eprintln!("{}{}", ran.output, ran.errors);
        }
        has_all
    };
    let parts = ["\nbroken ", "\n    main+", " user/chello/c/chello.c:"];
    expect(has(&ran, &parts), "db didn't show a crash");

    let args = ["/boot/bin/rc", "-c", "exec /boot/bin/chello abort"];
    let ran = db(&args, "cont\nstack\nkill\n");
    let parts = ["_start+0x0\nit may run another program now", "\nbroken ", "\n    0x"];
    expect(has(&ran, &parts), "db didn't follow a program into the next");
    let ran = db(&args, "break main\ncont\ncont\nmem 10000 1\nstack\nkill\n");
    let parts = ["\nbreakpoint: main+0x0\n", "\nit may run another program now", "\nbroken "];
    let is_told = has(&ran, &parts) && has(&ran, &["\n10000: ", "\n    0x"]);
    let next = ran.output.split_once("it may run").map_or("", |(_, next)| next);
    let has_names = next.contains('+') || next.contains(".rs:");
    expect(is_told && !has_names, "db had the names of the program before an exec");
}

/// A process that counts by an atomic sequence is stepped over that, from a breakpoint at its
/// start, and counts on when `db` has left it.  So it does after interrupts, which may come at any
/// moment, and without which the last steps would take for ever.
fn check_an_atomic() {
    let count = COUNT.as_ptr();
    // SAFETY: the loop changes only the count and registers that a call may change.
    let pid = child(0, || unsafe { steps_atomic(count) });
    let commands = "break steps_atomic\ncont\nstep\ncont\nstep 40\ncont\nstep\n";
    let ran = db(&[&alloc::format!("{pid}")], commands);
    let (at, behind) = ("breakpoint: steps_atomic+0x0", "step: steps_atomic+0xc");
    let started = ["stop: *", "break steps_atomic+0x0", at, behind];
    expect_lines(&ran, &[&started[..], &[at, "step: steps_atomic+*", at, behind]].concat());
    let counted = || {
        expect_sent(pid, "stop");
        let found = u64::from_le_bytes(memory(pid, count as u64));
        expect_sent(pid, "start");
        found
    };
    let before = counted();
    while counted() == before {
        libr9::sleep(5);
    }

    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    child(libr9::RFNOWAIT | libr9::RFFDG, || interrupt_db(pid));
    expect(libr9::close(w), "a pipe was not closed");
    db(&[&alloc::format!("{pid}")], "break steps_atomic\nstep 1000000000\nquit\n");
    expect(libr9::read(r, &mut [0; 1]) == Some(0) && libr9::close(r), "the pipe has bytes");
    let before = counted();
    while counted() == before {
        libr9::sleep(5);
    }
    expect_sent(pid, "kill");
    collect("killed");
}

/// A thread that comes to [`steps_met`] again and again, and ends.
extern "C" fn meet_on(own: usize) -> ! {
    for round in 0..MEETINGS {
        // SAFETY: the function only sleeps, and changes only registers that a call may change.
        unsafe { steps_met(((round + own) % 3) as u64) };
        MET.fetch_add(1, Ordering::Relaxed);
    }
    if IS_TO_FAULT.load(Ordering::Relaxed) {
        // SAFETY: nothing is there, so the instruction ends the program, as is wanted.
        unsafe { core::arch::asm!("str xzr, [{0}]", in(reg) 8u64) };
    }
    HAVE_MET.fetch_add(1, Ordering::Release);
    if IS_TO_LEAVE.load(Ordering::Relaxed) {
        let (path, time) = ("/boot/bin/sleep", "1");
        let pairs = [[path.as_ptr() as u64, path.len() as u64], [time.as_ptr() as u64, 1]];
        let args = [path.as_ptr() as u64, path.len() as u64, pairs.as_ptr() as u64, 2];
        call_there(EXEC, args);
    }
    libr9::exits_alone("")
}

/// Do the system call `number` at [`steps_call`].
fn call_there(number: u64, args: [u64; 4]) {
    // SAFETY: the callers give calls that write to no memory but what is made for that, and that
    // changes only what a call may change.
    unsafe {
        core::arch::asm!("bl steps_call", inlateout("x8") number => _, inlateout("x0") args[0] => _,
            in("x1") args[1], in("x2") args[2], in("x3") args[3], out("x30") _)
    }
}

/// A thread that reads [`FED`] bytes from the pipe `from`.
extern "C" fn read_on(from: usize) -> ! {
    static BYTE: AtomicU64 = AtomicU64::new(0);
    for _ in 0..FED {
        call_there(PREAD, [from as u64, BYTE.as_ptr() as u64, 1, u64::MAX]);
        MET.fetch_add(1, Ordering::Release);
    }
    libr9::exits_alone("")
}

/// Write each byte only once the thread that reads has long come to ask for it.
fn feed() -> ! {
    let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("no pipe"));
    // SAFETY: the thread uses only its own stack, atomics and bare system calls.
    let started = unsafe { libr9::rfork_thread(0, read_on, 32 << 10, from as usize) };
    started.unwrap_or_else(|| libr9::fail("rfork", libr9::last_error()));
    for count in 0..FED {
        while MET.load(Ordering::Acquire) < count {
            libr9::sleep(1);
        }
        libr9::sleep(5);
        expect(libr9::write_all(to, b"x"), "a write failed");
    }
    while MET.load(Ordering::Acquire) < FED {
        libr9::sleep(1);
    }
    libr9::exits("")
}

/// The program that [`check_threads`] debugs.  It fails when a thread has done too little.
pub fn meet() -> ! {
    let has = |what| libr9::args().nth(2) == Some(what);
    IS_TO_LEAVE.store(has(LEAVE), Ordering::Relaxed);
    IS_TO_FAULT.store(has(FAULT), Ordering::Relaxed);
    if has(FEED) {
        feed()
    }
    for own in 0..MEETERS {
        // SAFETY: the thread uses only its own stack, atomics and bare system calls.
        let started = unsafe { libr9::rfork_thread(0, meet_on, 32 << 10, own) };
        started.unwrap_or_else(|| libr9::fail("rfork", libr9::last_error()));
    }
    while HAVE_MET.load(Ordering::Acquire) < MEETERS {
        libr9::sleep(1);
    }
    // SAFETY: as in the threads.
    unsafe { steps_met(0) };
    let has_all = MET.load(Ordering::Relaxed) == MEETERS * MEETINGS;
    libr9::exits(if has_all { "" } else { "a thread did too little" })
}

/// A breakpoint stops all threads of a program, each is told of as often as it comes there, also when
/// that is right after a call in which it slept, and the program ends as it does alone.
fn check_threads() {
    for (place, name) in [("steps_met", "steps_met+0x0"), ("steps_met+8", "steps_met+0x8")] {
        let conts = "cont\n".repeat(MEETERS * MEETINGS + 2);
        let ran = db(&["/boot/bin/selftest", MEET], &alloc::format!("break {place}\n{conts}"));
        let wanted = alloc::format!("breakpoint: {name}");
        let told = ran.output.lines().filter(|line| line.ends_with(&wanted)).count();
        let is_right = told == MEETERS * MEETINGS + 1
            && ran.output.ends_with(" ended\n")
            && ran.errors.is_empty()
            && ran.status.is_empty();
        if !is_right {
            libr9::eprintln!("{told}: {}{}{}", ran.output, ran.errors, ran.status);
        }
        expect(is_right, "a thread passed a breakpoint, or db was in the way");
    }

    check_threads_that_leave();
    check_calls_of_threads();
    let commands = "break steps_met\ncont\ncont\nthreads\nstacks\nstep\nthreads\ndelete\ncont\n";
    let ran = db(&["/boot/bin/selftest", MEET], commands);
    let marked = ran.output.lines().filter(|line| line.starts_with("> ")).count();
    let has_all = ran.output.lines().filter(|line| line.starts_with("  ")).count() >= 6
        && ran.output.contains(" step: steps_met+0x4\n");
    let is_right =
        marked == 3 && has_all && ran.output.ends_with(" ended\n") && ran.errors.is_empty();
    if !is_right {
        libr9::eprintln!("{}{}{}", ran.output, ran.errors, ran.status);
    }
    expect(is_right, "db printed something else of threads");
}

/// The current thread runs another program, and a thread has a fault, which ends all others.
fn check_threads_that_leave() {
    let conts = "cont\n".repeat(MEETERS * MEETINGS + 2);
    let commands = alloc::format!("break steps_met\n{conts}");
    let ran = db(&["/boot/bin/selftest", MEET, LEAVE], &commands);
    let next = ran.output.rsplit_once(" has left, and ").map_or("", |(_, next)| next);
    let has_followed = next.contains(" is current\n")
        && next.contains("breakpoint: steps_met+0x0\n")
        && ran.output.ends_with(" ended\n")
        && ran.errors.is_empty();
    if !has_followed {
        libr9::eprintln!("{}{}{}", ran.output, ran.errors, ran.status);
    }
    expect(has_followed, "db stayed with a thread that runs another program");

    let ran = db(&["/boot/bin/selftest", MEET, FAULT], "cont\nthreads\nstack\ncont\nkill\n");
    let lines = ran.output.lines().filter(|line| line.starts_with("> ")).count();
    let is_kept = ran.output.contains("\nbroken ")
        && ran.output.contains("    selftest::steps::meet_on+")
        && lines == 1
        && ran.errors == "db: cont: it crashed, and can't go on\n";
    if !is_kept {
        libr9::eprintln!("{}{}{}", ran.output, ran.errors, ran.status);
    }
    expect(is_kept, "db didn't show the thread that had a fault");
}

/// A breakpoint at a call that waits for another thread holds nobody up.  Nor does one at a call that
/// has a thread run another program, which then runs, also after a step over that.
fn check_calls_of_threads() {
    let conts = "cont\n".repeat(FED + 2);
    let commands = alloc::format!("break steps_call\n{conts}");
    let ran = db(&["/boot/bin/selftest", MEET, FEED], &commands);
    let told = ran.output.lines().filter(|line| line.ends_with("breakpoint: steps_call+0x0"));
    let is_right = told.count() == FED && ran.output.ends_with(" ended\n") && ran.errors.is_empty();
    if !is_right {
        libr9::eprintln!("{}{}{}", ran.output, ran.errors, ran.status);
    }
    expect(is_right, "db was in the way of a call");

    for after in ["cont\n", "step\n"] {
        let rest = alloc::format!("{after}delete\n{}", "cont\n".repeat(MEETERS + 2));
        let commands = alloc::format!("break steps_call\ncont\n{rest}");
        let ran = db(&["/boot/bin/selftest", MEET, LEAVE], &commands);
        let is_right = ran.output.contains("breakpoint: steps_call+0x0\n")
            && ran.output.ends_with(" ended\n")
            && ran.errors.is_empty();
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        let is_stopped = processes.iter().any(|one| one.name == "sleep" && one.state == "Stopped");
        if !is_right || is_stopped {
            libr9::eprintln!("{}{}{}", ran.output, ran.errors, ran.status);
        }
        expect(is_right, "db was in the way of an exec");
        expect(!is_stopped, "a program that a thread runs was left stopped");
    }
}

/// Send interrupts to the `db` that has stopped the process `pid`, until it has ended.  The end of
/// this process closes the pipe that the test waits for, so no later `db` gets one.
fn interrupt_db(pid: u64) {
    wait_stopped_by_other(pid);
    let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
    let db = processes.iter().find(|process| process.name == "db").map(|process| process.pid);
    let db = db.unwrap_or_else(|| libr9::exits("selftest: db is not there"));
    while !libr9::has_ended(db) {
        if let Ok(note) = libr9::File::open(&alloc::format!("/proc/{db}/note"), libr9::OWRITE) {
            _ = note.write(b"interrupt");
        }
        libr9::sleep(20);
    }
    libr9::exits("")
}

/// Wait until somebody has the process `pid` stopped.
fn wait_stopped_by_other(pid: u64) {
    let is_stopped = || {
        let found = libr9::process(pid).ok().flatten();
        found.is_some_and(|found| found.state == "Stopped")
    };
    while !is_stopped() {
        libr9::sleep(1);
    }
}

/// A program that isn't there, a process that isn't there, a wrong command, and wrong arguments.
fn check_the_errors() {
    let missing = "db: /boot/bin/nothing: file does not exist\n";
    let ran = db(&["/boot/bin/nothing"], "");
    expect(ran.errors == missing && ran.output.contains(" ended: "), "db started nothing");
    let gone = db(&["999999999"], "");
    let is_told = gone.errors.starts_with("db: 999999999: ") && !gone.status.is_empty();
    expect(is_told && gone.output.is_empty(), "db found a process");
    let ran = db(&["/boot/bin/test", "a", "=", "a"], "jump\nkill\n");
    expect(ran.errors == "db: jump: no such command\n", "db did a wrong command");
    for wrong in [&[][..], &["1", "2"], &["-a"]] {
        db(wrong, "").expect_error("", "usage: db pid | program [arg ...]\n", "usage");
    }
}

fn become_user(name: &str) {
    let user = libr9::File::open("/dev/user", libr9::OWRITE);
    let is_changed = user.and_then(|user| user.write(name.as_bytes())).is_ok();
    expect(is_changed, "the user is not changed");
}

/// Be none after a while, and then sleep.
pub fn turn() -> ! {
    libr9::sleep(500);
    become_user("none");
    libr9::sleep(600_000);
    libr9::exits("not ended")
}

/// `db` of a user ends when its input does, though its process has become another user's meanwhile.
fn check_another_user() {
    const OWN: u64 = libr9::RFFDG | libr9::RFNAMEG | libr9::RFENVG;
    let pid = child(OWN, || {
        become_user("ann");
        libr9::exec("/boot/bin/selftest", &[TURN]);
    });
    child(OWN, || {
        become_user("ann");
        while libr9::open(&alloc::format!("/proc/{pid}/regs"), libr9::OREAD).is_none() {
            libr9::sleep(1);
        }
        let ran = db(&[&alloc::format!("{pid}")], "cont\n");
        let is_told = ran.errors == "db: cont: permission denied\n";
        expect(is_told && ran.status == "permission denied", &ran.errors);
        libr9::exits("")
    });
    collect("");
    expect_sent(pid, "kill");
    collect("killed");
}

/// `db` ends a process that somebody else waits for.  The three may end in any order, and what ran
/// `db` has the status of the first.
fn check_a_kill_beside_another() {
    let pid = child(libr9::RFFDG, || _ = libr9::sleep(600_000));
    let control = libr9::File::open(&alloc::format!("/proc/{pid}/ctl"), libr9::OWRITE);
    let waiter = child(libr9::RFFDG, || {
        _ = control.map(|control| control.write(b"waitstop"));
        libr9::exits("")
    });
    super::interrupt::wait_asleep(waiter);
    let ran = db(&[&alloc::format!("{pid}")], "kill\n");
    expect(ran.errors == alloc::format!("db: {pid}: in use\n"), &ran.errors);
    let mut ended = [ran.status, super::notes::wait_status(), super::notes::wait_status()];
    ended.sort();
    expect(ended == ["", "in use", "killed"], "db left a process");
}

/// Wait until the process `pid`, which may be asleep in a call, has come to the stop it is to make,
/// and no processor has it.
#[track_caller]
fn wait_stopped(pid: u64) {
    loop {
        let found = libr9::process(pid).ok().flatten().expect("a process ended");
        if found.state == "Stopped" {
            return expect_sent(pid, "stop");
        }
        libr9::sleep(1);
    }
}

/// Have the process `pid` do one instruction, and give the registers that it has then.
#[track_caller]
fn step(pid: u64) -> [u64; 34] {
    expect_sent(pid, "step");
    expect_reason(pid, " step");
    registers(pid)
}

/// A process that is stopped in [`steps_walk`], with this program's handler of notes or none, and
/// its registers.
fn walker(has_handler: bool) -> (u64, [u64; 34]) {
    let pid = child(0, || {
        if !has_handler {
            libr9::notify(None);
        }
        // SAFETY: the loop changes only registers that a call may change, and never returns.
        unsafe { steps_walk() }
    });
    let start = steps_walk as *const () as u64;
    loop {
        expect_sent(pid, "stop");
        wait_stopped(pid);
        let found = registers(pid);
        if (start..start + 20).contains(&found[PC]) {
            return (pid, found);
        }
        expect_sent(pid, "start");
        libr9::sleep(1);
    }
}

/// Each step does one instruction, whatever interrupts it, and a system call is one.
fn check_a_walk() {
    let (pid, mut found) = walker(false);
    let start = steps_walk as *const () as u64;
    for _ in 0..STEPS {
        let mut expected = found;
        let place = found[PC] - start;
        expected[PC] = start + (place + 4) % 20;
        match place {
            0 => expected[9] += 1,
            4 => expected[0] = 1,
            8 => expected[8] = SLEEP,
            12 => expected[0] = 0,
            _ => {}
        }
        found = step(pid);
        if found[..=PC] != expected[..=PC] {
            libr9::eprintln!("selftest: steps: at {place}: {found:x?}, not {expected:x?}");
            expect(false, "a step did something else");
        }
    }
    expect_sent(pid, "start");
    expect_refused(pid, "step", "process not stopped");
    expect_sent(pid, "kill");
    collect("killed");
}

/// A note that is due stops a step before the instruction.  The next step ends at the first
/// instruction of the handler, or with the process if it has none.
fn check_a_note() {
    for has_handler in [true, false] {
        let (pid, before) = walker(has_handler);
        let note = libr9::File::open(&alloc::format!("/proc/{pid}/note"), libr9::OWRITE);
        expect(note.is_ok_and(|note| note.write(b"look here").is_ok()), "a note was not sent");
        expect_sent(pid, "step");
        expect_reason(pid, " note look here");
        expect(registers(pid)[PC] == before[PC], "an instruction was done before the note");
        if has_handler {
            let found = step(pid);
            let is_handler = found[0] == found[SP] && found[1] == 9 && found[9] == 0;
            expect(is_handler, "a step didn't end at the start of the handler");
            expect(step(pid)[PC] != found[PC], "the handler doesn't step");
            expect_sent(pid, "kill");
            collect("killed");
        } else {
            expect_refused(pid, "step", "process does not exist");
            collect("look here");
        }
    }
}

/// The step of an exec ends before the first instruction of the new program.
fn check_an_exec() {
    let path = "/boot/bin/test";
    let pid = child(0, || {
        let args = [path, "a", "=", "a"].map(|arg| [arg.as_ptr() as u64, arg.len() as u64]);
        while MAY_CALL.load(Ordering::Relaxed) == 0 {
            core::hint::spin_loop();
        }
        // SAFETY: the registers are those of an exec, whose arguments stay where they are.
        unsafe {
            core::arch::asm!(
                "bl {call}",
                call = sym steps_call,
                in("x8") EXEC,
                inlateout("x0") path.as_ptr() => _,
                in("x1") path.len(),
                in("x2") args.as_ptr(),
                in("x3") args.len(),
                clobber_abi("C"),
            );
        }
        libr9::exits("no exec")
    });
    let call = steps_call as *const () as u64;
    expect_sent(pid, "stop");
    let whole: [u8; 4] = memory(pid, call);
    expect_written(pid, "mem", call, &brk(1).to_le_bytes());
    expect_written(pid, "mem", MAY_CALL.as_ptr() as u64, &1u64.to_le_bytes());
    expect_sent(pid, "startstop");
    expect_reason(pid, " breakpoint");
    expect_written(pid, "mem", call, &whole);
    set_registers(pid, &registers(pid));

    let found = step(pid);
    let is_new = found[0] == 4 && found[2..31].iter().all(|&x| x == 0) && found[PC] != call + 4;
    expect(is_new, "a step didn't end at the start of the new program");
    let next = step(pid);
    expect(next != found, "the new program doesn't step");
    expect_sent(pid, "start");
    collect("");
}
