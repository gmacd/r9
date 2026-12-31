//! The checks of processes that share their memory.
//!
//! What such a process runs here is a function that uses no heap, prints nothing and ends with the
//! bare system call, since the library is made for one process.

use core::arch::{asm, naked_asm};

use super::broken::{KEPT, LIMIT, find};
use super::harness::{expect, read_file, write_file};
use super::inspect::{PC, SP, is_in, open, registers, segments};
use super::interrupt::wait_asleep;
use super::notes::{collect, send, wait_status};
use super::stops::expect_sent;
use super::*;

/// The numbers of the system calls that a member makes.
const EXITS: u64 = 0;
pub(super) const RFORK: u64 = 1;
const AWAIT: u64 = 2;
const SLEEP: u64 = 4;
const NSEC: u64 = 5;
const PREAD: u64 = 8;
const PWRITE: u64 = 9;
const EXEC: u64 = 17;
const EXITSALL: u64 = 31;

/// The lengths of the smallest and the largest stack.
pub(super) const SMALL: usize = 16 * 1024;
const LARGE: usize = 2 * 1024 * 1024;

/// How many [`stress`] starts, how many of them are there at once, and after how many the program
/// is copied.
const MANY: usize = 10_000;
const AT_ONCE: usize = 8;
const COPIED: usize = 250;

/// How often [`stress`] ends a program in each way.
const ENDS: usize = 10;

/// What a member finds as it starts: x0 to x30, its stack pointer and its thread pointer.
const START_WORDS: usize = 33;
static START: [AtomicU64; START_WORDS] = [const { AtomicU64::new(1) }; START_WORDS];

/// What a member leaves for the others.
static WORD: AtomicU64 = AtomicU64::new(0);

/// The descriptors of a pipe.
static FROM: AtomicU64 = AtomicU64::new(0);
static TO: AtomicU64 = AtomicU64::new(0);

/// Two pages into which a member reads.
#[repr(align(4096))]
struct Pages([AtomicU64; 1024]);
static PAGES: Pages = Pages([const { AtomicU64::new(7) }; 1024]);

/// Run every check but the stress.
pub fn check() {
    check_start();
    check_refused();
    check_ends();
    check_stops(STOPS);
    check_a_step_that_starts_one();
    check_a_wait_cut_short();
    check_a_trace_of_one_held();
    check_first_ends();
    check_exec();
    check_fork();
    check_read();
    expect(stacks() == 0, "a stack is left");
    libr9::println!("threads: ok");
}

/// Make the system call `number`.
pub(super) fn call(number: u64, args: [usize; 4]) -> usize {
    let result;
    // SAFETY: the call is the kernel's convention.  Each caller gives it memory that is there and
    // that nobody else uses.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") number => _,
            inlateout("x0") args[0] => result,
            in("x1") args[1],
            in("x2") args[2],
            in("x3") args[3],
            options(nostack)
        );
    }
    result
}

/// End this process, and no other, with `status`.
pub(super) fn end(status: &str) -> ! {
    loop {
        call(EXITS, [status.as_ptr() as usize, status.len(), 0, 0]);
    }
}

/// Start a member at `entry`, and return its pid.
#[track_caller]
pub(super) fn start(entry: extern "C" fn(usize) -> !, stack_len: usize, arg: usize) -> u64 {
    // SAFETY: every entry here uses only its own stack, atomics and bare system calls.
    let child = unsafe { libr9::rfork_thread(0, entry, stack_len, arg) };
    child.unwrap_or_else(|| libr9::fail("rfork", libr9::last_error()))
}

/// How many stacks of members this process has.
fn stacks() -> usize {
    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    segments(own).iter().filter(|segment| segment.0 == "Thread").count()
}

/// Put all registers into [`START`], whose address is the argument, and go on in [`started`].
#[unsafe(naked)]
extern "C" fn note_start(_at: usize) -> ! {
    naked_asm!(
        "stp x0, x1, [x0]",
        "stp x2, x3, [x0, #16]",
        "stp x4, x5, [x0, #32]",
        "stp x6, x7, [x0, #48]",
        "stp x8, x9, [x0, #64]",
        "stp x10, x11, [x0, #80]",
        "stp x12, x13, [x0, #96]",
        "stp x14, x15, [x0, #112]",
        "stp x16, x17, [x0, #128]",
        "stp x18, x19, [x0, #144]",
        "stp x20, x21, [x0, #160]",
        "stp x22, x23, [x0, #176]",
        "stp x24, x25, [x0, #192]",
        "stp x26, x27, [x0, #208]",
        "mov x1, x29",
        "stp x28, x1, [x0, #224]",
        "mov x1, sp",
        "stp x30, x1, [x0, #240]",
        "mrs x1, tpidr_el0",
        "str x1, [x0, #256]",
        "mov x0, sp",
        "b {started}",
        started = sym started,
    )
}

/// The rest of [`note_start`], with the top of the stack: all of that is there, and zero but for
/// what this function has put there.
extern "C" fn started(top: usize) -> ! {
    let below = (top - SMALL..top - SMALL / 2).step_by(8);
    // SAFETY: the stack has [`SMALL`] bytes, and this function uses less than half of it.
    let is_zero = below.into_iter().all(|at| unsafe { (at as *const u64).read_volatile() } == 0);
    end(if is_zero { "started" } else { "a stack is not zero" })
}

/// A member starts with its argument, a stack of its own and nothing else, in the same memory.
fn check_start() {
    let arg = START.as_ptr() as usize;
    for len in [SMALL, SMALL + 1, LARGE] {
        start(note_start, len, arg);
        collect("started");
        let found: [u64; START_WORDS] =
            core::array::from_fn(|i| START[i].swap(1, Ordering::Relaxed));
        let [sp, thread] = [found[31], found[32]];
        expect(found[0] == arg as u64 && thread == arg as u64, "the argument of a member");
        expect(found[1..31].iter().all(|&word| word == 0), "the registers of a member");
        expect(sp != 0 && sp.is_multiple_of(4096), "the stack pointer of a member");
        expect(stacks() == 0, "the stack of a member that has ended");
    }
}

/// What a member can't start with, which leaves nothing.
fn check_refused() {
    let data = START.as_ptr() as usize;
    let text = note_start as extern "C" fn(usize) -> ! as usize;
    let flags = (libr9::RFPROC | libr9::RFMEM) as usize;
    let cases = [
        (libr9::RFMEM as usize, text, SMALL, "bad flags"),
        (flags, data, SMALL, "bad address"),
        (flags, 0, SMALL, "bad address"),
        (flags, usize::MAX, SMALL, "bad address"),
        (flags, text, 0, "bad argument"),
        (flags, text, SMALL - 1, "bad argument"),
        (flags, text, LARGE + 1, "bad argument"),
        (flags, text, usize::MAX, "bad argument"),
    ];
    for (flags, entry, len, why) in cases {
        expect(call(RFORK, [flags, entry, len, 0]) == usize::MAX, why);
        expect(libr9::last_error().as_str() == why, why);
    }
    expect(stacks() == 0, "a stack without a member");
}

/// How a program of several members ends.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    /// A member overflows its stack.
    Fault,
    /// A member ends all.
    All,
    /// The first process does, as the library ends a program.
    First,
    /// A member is killed.
    Kill,
    /// A member has a note that nobody handles.
    Note,
}

/// How many members of [`check_end`] are at what they do.
static READY: AtomicU64 = AtomicU64::new(0);

/// Wait until [`WORD`] is odd.
fn wait_for_word() {
    while WORD.load(Ordering::Acquire) % 2 == 0 {
        call(SLEEP, [1, 0, 0, 0]);
    }
}

fn sleep_long() -> ! {
    loop {
        call(SLEEP, [600_000, 0, 0, 0]);
    }
}

/// Run for ever, sleep for ever, copy the program for ever.
extern "C" fn run_on(_: usize) -> ! {
    READY.fetch_add(1, Ordering::Release);
    loop {
        core::hint::spin_loop();
    }
}

extern "C" fn sleep_on(_: usize) -> ! {
    READY.fetch_add(1, Ordering::Release);
    sleep_long()
}

extern "C" fn copy_on(_: usize) -> ! {
    READY.fetch_add(1, Ordering::Release);
    let mut message = [0u8; 256];
    loop {
        if call(RFORK, [libr9::RFPROC as usize, 0, 0, 0]) == 0 {
            end("")
        }
        call(AWAIT, [message.as_mut_ptr() as usize, message.len(), 0, 0]);
    }
}

/// Wait for the word, and overflow the stack.
extern "C" fn fault(at: usize) -> ! {
    wait_for_word();
    overflow(at)
}

/// Wait for the word, and end all.
extern "C" fn end_all(_: usize) -> ! {
    wait_for_word();
    end_all_now()
}

/// End the program with the status `all`.
pub(super) fn end_all_now() -> ! {
    let status = "all";
    loop {
        call(EXITSALL, [status.as_ptr() as usize, status.len(), 0, 0]);
    }
}

/// Every way in which a program ends.
fn check_ends() {
    [End::Fault, End::All, End::First, End::Kill, End::Note].into_iter().for_each(check_end);
}

/// A program ends as `how` says while a member runs, one sleeps and one copies it: all of them
/// end, and the first process has the reason of the one that began.  One that faults is kept, right
/// above the page that it couldn't write.
fn check_end(how: End) {
    WORD.store(0, Ordering::Relaxed);
    READY.store(0, Ordering::Relaxed);
    let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
    notes::child(libr9::RFFDG, || {
        expect(libr9::close(from), "a close failed");
        let sleeper = start(sleep_on, SMALL, 0);
        start(run_on, SMALL, 0);
        start(copy_on, SMALL, 0);
        let last = match how {
            End::Fault => start(fault, SMALL, START.as_ptr() as usize),
            End::All => start(end_all, SMALL, 0),
            _ => sleeper,
        };
        while READY.load(Ordering::Acquire) < 3 {
            libr9::sleep(1);
        }
        expect(libr9::write_all(to, &last.to_ne_bytes()), "a write failed");
        if how == End::First {
            libr9::exits("first")
        }
        WORD.store(1, Ordering::Release);
        sleep_long()
    });
    expect(libr9::close(to), "a close failed");
    let mut pid = [0; 8];
    expect(libr9::read(from, &mut pid) == Some(8), "a program did not start");
    let pid = u64::from_ne_bytes(pid);
    match how {
        End::Kill => send(pid, "ctl", "kill"),
        End::Note => send(pid, "note", "a note"),
        _ => {}
    }
    let status = wait_status();
    expect(libr9::read(from, &mut [0]) == Some(0), "one that was left wrote");
    expect(libr9::close(from), "a close failed");
    let expected = match how {
        End::All => "all",
        End::First => "first",
        End::Kill => "killed",
        End::Note => "a note",
        End::Fault => return check_kept(pid, &status),
    };
    expect(status == expected, &status);
    while find(pid).is_some() {
        libr9::sleep(1);
    }
}

/// The process `pid` is kept after the overflow with which its program has ended, for `status`.
fn check_kept(pid: u64, status: &str) {
    send(pid, "ctl", "waitstop");
    expect(find(pid).is_some_and(|kept| kept.is_broken()), "a fault was not kept");
    let (found, segments) = (registers(pid), segments(pid));
    let why = alloc::format!("fault: data abort at {:#x} pc ", found[SP] - 16);
    expect(status.starts_with(&why), status);
    let is_there = is_in(&segments, "Text", found[PC]) && is_in(&segments, "Thread", found[SP]);
    expect(is_there && !is_in(&segments, "Thread", found[SP] - 16), "where a stack ends");
    send(pid, "ctl", "kill");
}

/// How often [`check`] has a program stopped and started.
const STOPS: usize = 20;

/// What the members of [`check_stops`] count.
static COUNTS: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];

/// Count for ever.
extern "C" fn count_on(own: usize) -> ! {
    READY.fetch_add(1, Ordering::Release);
    loop {
        COUNTS[own].fetch_add(1, Ordering::Relaxed);
    }
}

extern "C" fn count_once(own: usize) -> ! {
    COUNTS[own].fetch_add(1, Ordering::Relaxed);
    end("")
}

/// Start others for ever, which count and end.
extern "C" fn breed_on(own: usize) -> ! {
    READY.fetch_add(1, Ordering::Release);
    let mut message = [0u8; 256];
    let flags = (libr9::RFPROC | libr9::RFMEM) as usize;
    loop {
        call(RFORK, [flags, count_once as extern "C" fn(usize) -> ! as usize, SMALL, own]);
        call(AWAIT, [message.as_mut_ptr() as usize, message.len(), 0, 0]);
    }
}

/// What the `ctl` of the process `pid` says of its stop.
pub(super) fn stop_of(pid: u64) -> String {
    let text = read_file(&alloc::format!("/proc/{pid}/ctl"));
    let text = String::from_utf8_lossy(&text);
    text.trim_end().split_once(' ').map_or(String::new(), |(_, reason)| reason.into())
}

/// The processes that have the memory of `pid`.
fn members(pid: u64) -> Vec<u64> {
    let text = read_file(&alloc::format!("/proc/{pid}/members"));
    let text = String::from_utf8_lossy(&text);
    text.lines().map(|line| line.parse().unwrap_or(0)).collect()
}

/// Members that count, sleep, start others and copy the program are stopped together `rounds`
/// times.  None of them does anything until they are started, and a note to one stops all.
fn check_stops(rounds: usize) {
    READY.store(0, Ordering::Relaxed);
    let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
    let first = notes::child(libr9::RFFDG, || {
        expect(libr9::close(from), "a close failed");
        let counter = start(count_on, SMALL, 0);
        start(count_on, SMALL, 1);
        start(breed_on, SMALL, 2);
        start(copy_on, SMALL, 0);
        start(sleep_on, SMALL, 0);
        while READY.load(Ordering::Acquire) < 5 {
            libr9::sleep(1);
        }
        expect(libr9::write_all(to, &counter.to_ne_bytes()), "a write failed");
        sleep_long()
    });
    expect(libr9::close(to), "a close failed");
    let mut counter = [0; 8];
    expect(libr9::read(from, &mut counter) == Some(8), "a program did not start");
    let counter = u64::from_ne_bytes(counter);

    let memory = open(first, "mem");
    let counts = || {
        let mut bytes = [0; 24];
        let len = libr9::pread(memory.fd(), &mut bytes, COUNTS.as_ptr() as i64);
        expect(len == Some(24), "no memory of those that are stopped");
        bytes
    };
    let mut before = [0; 24];
    for round in 0..rounds {
        expect_sent(if round % 2 == 0 { first } else { counter }, "stopall");
        let all = members(counter);
        let is_right = all.len() >= 6
            && all.is_sorted()
            && [first, counter].iter().all(|pid| all.contains(pid));
        expect(is_right, "the members of a program");
        for &pid in &all {
            let reason = stop_of(pid);
            expect(["stop", "pending"].contains(&reason.as_str()), &reason);
        }
        let found = counts();
        libr9::sleep(round as u64 % 3);
        expect(counts() == found, "one of those that are stopped runs");
        expect(found != before, "none ran");
        before = found;
        expect_sent(first, "startall");
        libr9::sleep(1 + round as u64 % 2);
    }

    expect_sent(first, "stopall");
    send(counter, "note", "a note");
    expect_sent(first, "startstopall");
    expect(stop_of(counter) == "note a note", "a note did not stop its process");
    let rest = members(first).into_iter().filter(|&pid| pid != counter);
    rest.map(stop_of).for_each(|reason| {
        expect(["stop", "pending"].contains(&reason.as_str()), &reason);
    });
    send(first, "ctl", "kill");
    collect("killed");
    expect(libr9::read(from, &mut [0]) == Some(0), "one that was left wrote");
    expect(libr9::close(from), "a close failed");
}

/// In a program that is stopped a step of one over the call that starts another leaves none running.
fn check_a_step_that_starts_one() {
    for time in [100, 1000, 10_000] {
        let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
        let first = notes::child(libr9::RFFDG, || {
            start(count_on, SMALL, 0);
            expect(libr9::write_all(to, &[0]), "a write failed");
            libr9::sleep(time);
            start(count_on, SMALL, 1);
            sleep_long()
        });
        expect(libr9::read(from, &mut [0]) == Some(1), "a program did not start");
        expect(libr9::close(from) && libr9::close(to), "a close failed");
        expect_sent(first, "stopall");
        let is_early = stop_of(first) == "pending" && members(first).len() == 2;
        if is_early {
            while stop_of(first) != "stop" {
                libr9::sleep(1);
            }
            expect_sent(first, "stopall");
            while members(first).len() < 3 {
                expect_sent(first, "step");
            }
            let all = members(first);
            expect(all.iter().all(|&pid| !stop_of(pid).is_empty()), "one is not to stop");
            expect_sent(first, "stopall");
            let memory = open(first, "mem");
            let found = second_count(&memory);
            libr9::sleep(5);
            expect(second_count(&memory) == found, "one that was started in a step runs");
            expect_sent(first, "startall");
            let mut now = found;
            while now == found {
                libr9::sleep(1);
                expect_sent(first, "stopall");
                now = second_count(&memory);
                expect_sent(first, "startall");
            }
        }
        send(first, "ctl", "kill");
        collect("killed");
        if is_early {
            return;
        }
    }
    expect(false, "a program was never stopped in time");
}

/// Start the next, and end.
extern "C" fn pass_on(_: usize) -> ! {
    let flags = (libr9::RFPROC | libr9::RFMEM | libr9::RFNOWAIT) as usize;
    let entry = pass_on as extern "C" fn(usize) -> ! as usize;
    while (call(RFORK, [flags, entry, SMALL, 0]) as isize) < 0 {}
    end("")
}

/// When the one that waits for all of a program is killed all stop, also of those that start each
/// other all the time.
fn check_a_wait_cut_short() {
    for time in [3, 7, 20, 21] {
        let first = notes::child(libr9::RFFDG, || {
            start(pass_on, SMALL, 0);
            sleep_long()
        });
        while members(first).len() < 2 {
            libr9::sleep(1);
        }
        let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
        let waits = notes::child(libr9::RFFDG, || {
            expect_sent(first, "stopall");
            expect(libr9::write_all(to, &[0]), "a write failed");
            expect_sent(first, "startstopall");
        });
        expect(libr9::read(from, &mut [0]) == Some(1), "a program was not stopped");
        expect(libr9::close(from) && libr9::close(to), "a close failed");
        wait_asleep(waits);
        libr9::sleep(time);
        send(waits, "ctl", "kill");
        collect("killed");
        let is_still = || {
            let all = members(first);
            let is_stopped = |pid: u64| {
                let mut text = [0; 64];
                let control = libr9::File::open(&alloc::format!("/proc/{pid}/ctl"), libr9::OREAD);
                let len = control.and_then(|control| control.read(&mut text)).unwrap_or(0);
                text[..len].ends_with(b" stop\n")
            };
            let mut rest = all.iter().filter(|&&pid| pid != first);
            rest.all(|&pid| is_stopped(pid)) && members(first) == all && all.len() > 1
        };
        let is_soon = (0..500).any(|_| {
            libr9::sleep(1);
            is_still()
        });
        expect(is_soon, "one runs on after a wait for all was cut short");
        send(first, "ctl", "kill");
        collect("killed");
    }
}

/// Copy the program, whose copy writes a byte, and then run another.
extern "C" fn copy_and_leave(_: usize) -> ! {
    call(SLEEP, [100, 0, 0, 0]);
    if call(RFORK, [(libr9::RFPROC | libr9::RFNOWAIT) as usize, 0, 0, 0]) == 0 {
        call(PWRITE, [TO.load(Ordering::Relaxed) as usize, c"x".as_ptr() as usize, 1, usize::MAX]);
        end("")
    }
    let (path, time) = ("/boot/bin/sleep", "0");
    let args = [[path.as_ptr() as usize, path.len()], [time.as_ptr() as usize, time.len()]];
    call(EXEC, [path.as_ptr() as usize, path.len(), args.as_ptr() as usize, args.len()]);
    end("no exec")
}

/// A member of a stopped program that is brought from call to call has a child that isn't stopped,
/// and goes on when it runs another program.
fn check_a_trace_of_one_held() {
    let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
    TO.store(to, Ordering::Relaxed);
    let first = notes::child(libr9::RFFDG, || {
        libr9::sleep(20);
        start(copy_and_leave, SMALL, 0);
        sleep_long()
    });
    expect(libr9::close(to), "a close failed");
    while members(first).len() < 2 {
        libr9::sleep(1);
    }
    expect_sent(first, "stopall");
    let member = members(first).into_iter().max().unwrap_or(0);
    while stop_of(member) != "stop" {
        libr9::sleep(1);
    }
    expect_sent(first, "stopall");
    let control = libr9::File::open(&alloc::format!("/proc/{member}/ctl"), libr9::OWRITE)
        .unwrap_or_else(|err| libr9::fail("ctl", err));
    let ended = (0..100).find_map(|_| control.write(b"startsyscall").err());
    expect(ended.is_some_and(|err| err == "process not stopped"), "a trace went into a program");
    expect(!members(first).contains(&member), "a member has not left");
    expect(libr9::read(from, &mut [0]) == Some(1), "a child was stopped");
    while libr9::process(member).ok().flatten().is_some_and(|found| {
        expect(found.state != "Stopped", "a program was left stopped");
        found.name == "sleep"
    }) {
        libr9::sleep(1);
    }
    expect(libr9::close(from), "a close failed");
    send(first, "ctl", "kill");
    collect("killed");
}

/// What the second member of a program that is stopped has counted.
fn second_count(memory: &libr9::File) -> [u8; 8] {
    let mut bytes = [0; 8];
    let at = COUNTS[1].as_ptr() as i64;
    expect(libr9::pread(memory.fd(), &mut bytes, at) == Some(8), "no memory");
    bytes
}

/// Put the stack pointer where the argument says, and use more stack than there is.
#[unsafe(naked)]
extern "C" fn overflow(_at: usize) -> ! {
    naked_asm!("mov x1, sp", "str x1, [x0]", "1:", "str xzr, [sp, #-16]!", "b 1b")
}

/// Wait until [`WORD`] is odd, make it even, and write it to a pipe.
extern "C" fn outlive(at: usize) -> ! {
    wait_for_word();
    call(SLEEP, [20, 0, 0, 0]);
    let bytes = [WORD.load(Ordering::Relaxed) as u8 + at as u8];
    let to = TO.load(Ordering::Relaxed) as usize;
    call(PWRITE, [to, bytes.as_ptr() as usize, 1, usize::MAX]);
    end("")
}

/// The first process of a program ends, and another goes on in its memory.
fn check_first_ends() {
    WORD.store(0, Ordering::Relaxed);
    let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
    TO.store(to, Ordering::Relaxed);
    interrupt::child(0, || {
        start(outlive, SMALL, 40);
        WORD.store(1, Ordering::Release);
        end("first")
    });
    collect("first");
    let mut byte = [0];
    let is_right = libr9::read(from, &mut byte) == Some(1) && byte == [41];
    expect(is_right, "the memory went with the first process");
    expect(libr9::close(from) && libr9::close(to), "a close failed");
}

/// Run another program.
extern "C" fn run_other(_: usize) -> ! {
    let words = ["test", "a", "=", "a"];
    let pairs = words.map(|word| [word.as_ptr() as usize, word.len()]);
    let path = "/boot/bin/test";
    let args = [path.as_ptr() as usize, path.len(), pairs.as_ptr() as usize, pairs.len()];
    call(EXEC, args);
    end("no exec")
}

/// A member that runs another program leaves the memory, and its stack goes.
fn check_exec() {
    for _ in 0..3 {
        start(run_other, SMALL, 0);
    }
    (0..3).for_each(|_| collect(""));
    expect(stacks() == 0, "the stack of a member that has another program");
}

/// Copy the program as a member, and have the copy change what it has.
extern "C" fn copy(_: usize) -> ! {
    let own = black_box(AtomicU64::new(5));
    WORD.store(1, Ordering::Relaxed);
    match call(RFORK, [libr9::RFPROC as usize, 0, 0, 0]) {
        0 => {
            let is_same = own.swap(6, Ordering::Relaxed) == 5;
            end(if is_same && WORD.swap(2, Ordering::Relaxed) == 1 { "copy" } else { "no copy" })
        }
        usize::MAX => end("no fork"),
        _ => {}
    }
    let mut message = [0u8; 256];
    let len = call(AWAIT, [message.as_mut_ptr() as usize, message.len(), 0, 0]).min(256);
    let is_copy = message[..len].ends_with(b" 'copy'") || message[..len].ends_with(b" copy");
    let is_own = own.load(Ordering::Relaxed) == 5 && WORD.load(Ordering::Relaxed) == 1;
    end(if is_copy && is_own { "copied" } else { "a copy went wrong" })
}

/// A member that copies the program has a child with a memory of its own, and that stack.
fn check_fork() {
    start(copy, SMALL, 0);
    collect("copied");
    expect(WORD.load(Ordering::Relaxed) == 1, "a member's child wrote here");
    expect(stacks() == 0, "the stack of a member that forked");
}

/// Read the pipe into [`PAGES`], over the edge of the two pages.
extern "C" fn read_pipe(_: usize) -> ! {
    let at = PAGES.0.as_ptr() as usize + 4096 - 8;
    let from = FROM.load(Ordering::Relaxed) as usize;
    end(if call(PREAD, [from, at, 16, usize::MAX]) == 16 { "read" } else { "no read" })
}

/// A member sleeps in a read, whose memory a copy of the program has too by the time that the bytes
/// come.  They go to the member's program alone.
fn check_read() {
    let (from, to) = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
    FROM.store(from, Ordering::Relaxed);
    let word = |i: usize| PAGES.0[i].load(Ordering::Relaxed);
    let reader = start(read_pipe, SMALL, 0);
    wait_asleep(reader);
    let copy = interrupt::child(0, || {
        libr9::sleep(300);
        let is_old = (0..1024).all(|i| word(i) == 7);
        libr9::exits(if is_old { "old" } else { "a copy has the bytes" })
    });
    wait_asleep(copy);
    expect(libr9::write_all(to, &[3; 16]), "a write failed");
    let mut found = [wait_status(), wait_status()];
    found.sort();
    expect(found == ["old", "read"], "a read beside a fork");
    let new = u64::from_ne_bytes([3; 8]);
    let is_right = (0..1024).all(|i| word(i) == if (511..513).contains(&i) { new } else { 7 });
    expect(is_right, "a read beside a fork put its bytes elsewhere");
    expect(libr9::close(from) && libr9::close(to), "a close failed");
}

/// Count, use some of the stack, and end.
extern "C" fn count(own: usize) -> ! {
    let words = black_box([own; 64]);
    WORD.fetch_add(words[own % 64] as u64, Ordering::Relaxed);
    end("")
}

/// Start [`MANY`] members, some at a time, which end while others start and while the program is
/// copied.  Each finds its own argument.
pub fn stress() {
    write_file(LIMIT, alloc::format!("{KEPT}").as_bytes());
    (0..ENDS).for_each(|_| check_ends());
    write_file(LIMIT, b"0");
    check_stops(10 * STOPS);
    WORD.store(0, Ordering::Relaxed);
    for number in 0..MANY {
        if number >= AT_ONCE {
            collect("");
        }
        let len = if number % 100 == 0 { LARGE / 8 } else { SMALL };
        start(count, len, number);
        if number % COPIED == 0 {
            interrupt::child(0, || libr9::exits(""));
            collect("");
        }
    }
    (0..AT_ONCE).for_each(|_| collect(""));
    let sum = (MANY * (MANY - 1) / 2) as u64;
    expect(WORD.load(Ordering::Relaxed) == sum, "a member lost its argument");
    expect(stacks() == 0, "a stack is left of many");
}

/// The most memory that a program has in [`print_waits`], and how often it is copied.
const HUGE: usize = 1 << 30;
const COPIES: usize = 5;

/// The longest that a member took to end, in nanoseconds.
static LONGEST: AtomicU64 = AtomicU64::new(0);

/// Wait for the word, and a little for the copy to begin, leave the time and end.
extern "C" fn end_beside(_: usize) -> ! {
    wait_for_word();
    call(SLEEP, [2, 0, 0, 0]);
    START[0].store(call(NSEC, [0; 4]) as u64, Ordering::Release);
    end("")
}

/// Start one that ends, and take the time from there until it can be waited for.
extern "C" fn time_an_end(_: usize) -> ! {
    let mut message = [0u8; 256];
    call(
        RFORK,
        [
            (libr9::RFPROC | libr9::RFMEM) as usize,
            end_beside as extern "C" fn(usize) -> ! as usize,
            SMALL,
            0,
        ],
    );
    READY.store(1, Ordering::Release);
    call(AWAIT, [message.as_mut_ptr() as usize, message.len(), 0, 0]);
    let took = call(NSEC, [0; 4]) as u64 - START[0].load(Ordering::Acquire);
    LONGEST.fetch_max(took, Ordering::Relaxed);
    end("")
}

/// Print how long a member of a large program needs to end while another copies the program, and how
/// long the copy takes.
pub fn print_waits() {
    let sizes = core::iter::successors(Some(HUGE), |size| Some(size / 2));
    let grown = sizes.take(6).find_map(|size| Some((libr9::sbrk(size as isize)?, size)));
    let Some((base, size)) = grown else { libr9::fail("sbrk", libr9::last_error()) };
    for at in (base..base + size).step_by(4096) {
        // SAFETY: the kernel has just given this memory, and nobody else has it.
        unsafe { (at as *mut u8).write_volatile(1) };
    }
    let mut copied = 0;
    for _ in 0..COPIES {
        WORD.store(0, Ordering::Relaxed);
        READY.store(0, Ordering::Relaxed);
        start(time_an_end, SMALL, 0);
        while READY.load(Ordering::Acquire) == 0 {
            libr9::sleep(1);
        }
        WORD.store(1, Ordering::Release);
        libr9::sleep(1);
        let begun = libr9::nsec();
        interrupt::child(0, || end(""));
        copied = copied.max(libr9::nsec() - begun);
        (0..2).for_each(|_| collect(""));
    }
    let waited = LONGEST.load(Ordering::Relaxed);
    let size = size >> 20;
    libr9::println!(
        "cost: a copy of {size} MiB {copied} ns, the end of a member meanwhile {waited} ns"
    );
}
