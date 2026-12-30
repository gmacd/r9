//! The checks of what the kernel records of a program that a fault ends, in `/proc/crash`.
//!
//! The functions that crash are assembly, which puts the addresses of its own instructions into
//! [`PLACES`].  So the addresses in a record are compared with those the linker gave, and not
//! with what the program finds on its stack.
//!
//! Nothing here may print the word that the checks of a boot look for as the sign of a kernel
//! that has died, so what a program that panics writes is caught.

use core::arch::global_asm;

use super::harness::{capture, expect, read_file, write_file};
use super::interrupt::{child, wait_asleep};
use super::notes::{collect, send};
use super::*;

/// The argument with which the program only crashes, three calls deep.
pub const CRASH: &str = "crash";

/// The most return addresses in a record.
const FRAMES: usize = 32;

/// The crashes that are kept.
const KEPT: usize = 8;

/// How long the program sleeps that a note interrupts: an hour.
const LONG_MS: u64 = 60 * 60 * 1000;

/// More bytes than a pipe holds.
const MORE_THAN_A_PIPE: usize = 60_000;

/// The number in a `brk` that ends a program as a panic does, and what it ends with.
pub(super) const PANIC_TRAP: u16 = 0x7239;
const PANIC: &str = "panic";

global_asm!(
    r#"
    .pushsection .text.crashes, "ax", %progbits
    .balign 4

    .globl crashes_outer
    .type crashes_outer, %function
crashes_outer:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl crashes_middle
.Lcrashes_outer:
    ldp x29, x30, [sp], #16
    ret
    .size crashes_outer, . - crashes_outer

    .type crashes_middle, %function
crashes_middle:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl crashes_inner
.Lcrashes_middle:
    ldp x29, x30, [sp], #16
    ret
    .size crashes_middle, . - crashes_middle

    .type crashes_inner, %function
crashes_inner:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    cbnz x0, 1f
.Lcrashes_fault:
    ldr x1, [x0]
1:  mov x8, #{sleep}
    svc #0
.Lcrashes_slept:
    ldp x29, x30, [sp], #16
    ret
    .size crashes_inner, . - crashes_inner

    .globl crashes_deep
    .type crashes_deep, %function
crashes_deep:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    bl crashes_deep
.Lcrashes_deep:
    ldp x29, x30, [sp], #16
    ret
    .size crashes_deep, . - crashes_deep

    .globl crashes_wild
    .type crashes_wild, %function
crashes_wild:
    stp x0, x1, [sp, #-16]!
    ldp x29, x30, [sp], #16
.Lcrashes_wild:
    brk #1
    .size crashes_wild, . - crashes_wild

    .globl crashes_stray
    .type crashes_stray, %function
crashes_stray:
    brk #0
    .size crashes_stray, . - crashes_stray

    .globl crashes_near
    .type crashes_near, %function
crashes_near:
    brk #{near}
    .size crashes_near, . - crashes_near

    .globl crashes_ours
    .type crashes_ours, %function
crashes_ours:
    brk #{ours}
    .size crashes_ours, . - crashes_ours
    .popsection

    .pushsection .rodata.crashes_places, "a", %progbits
    .balign 8
    .globl crashes_places
    .type crashes_places, %object
crashes_places:
    .quad .Lcrashes_outer, .Lcrashes_middle, .Lcrashes_fault
    .quad .Lcrashes_slept, .Lcrashes_deep, .Lcrashes_wild
    .size crashes_places, . - crashes_places
    .popsection
    "#,
    sleep = const SLEEP,
    near = const PANIC_TRAP + 1,
    ours = const PANIC_TRAP,
);

/// The number of the `sleep` call.
const SLEEP: u64 = 4;

/// Addresses in the assembly: where its calls return to, and the instructions that fault or
/// are interrupted.
#[repr(C)]
struct Places {
    outer: u64,
    middle: u64,
    fault: u64,
    slept: u64,
    deep: u64,
    wild: u64,
}

unsafe extern "C" {
    /// Sleep for `ms` milliseconds three calls deep, or read from address 0 there when that is
    /// 0.
    fn crashes_outer(ms: u64);
    /// Call itself without end.
    fn crashes_deep();
    /// Execute a `brk` with these in the frame pointer and the link register.
    fn crashes_wild(fp: u64, lr: u64) -> !;
    /// Execute a `brk` with the number 0, with one that is not that of a panic by 1, and with
    /// that of a panic.
    fn crashes_stray() -> !;
    fn crashes_near() -> !;
    fn crashes_ours() -> !;
    /// The entry of every program.
    fn _start();

    safe static crashes_places: Places;
}

/// Run every check.
pub fn check() {
    check_calls();
    check_wild();
    check_overflow();
    check_handler();
    check_stray();
    check_message();
    check_c();
    check_kept();
    libr9::println!("crashes: ok");
}

/// Read from address 0, three calls deep.
pub fn crash_now() {
    // SAFETY: the function keeps the convention, up to a load that ends the process.
    unsafe { crashes_outer(0) }
}

/// One chain of a record.
#[derive(Default)]
struct Chain {
    pc: u64,
    lr: u64,
    at: Vec<u64>,
}

/// A record of `/proc/crash`.
struct Record {
    pid: u64,
    name: String,
    why: String,
    text: String,
    own: Chain,
    interrupted: Option<Chain>,
}

/// The records there are.
fn records() -> Vec<Record> {
    let text = String::from_utf8(read_file("/proc/crash")).unwrap_or_default();
    let mut records = Vec::new();
    for part in text.split_terminator("\n\n") {
        let Some(record) = parse(part) else {
            libr9::eprintln!("{part}");
            libr9::exits("selftest: a record of a crash was wrong")
        };
        records.push(record);
    }
    records
}

/// The record that the lines `text` are, or `None` when they are not as they should be.  Only a
/// program that an exec started has the lines of its file.
fn parse(text: &str) -> Option<Record> {
    let mut lines = text.lines();
    let is_exec = text.contains("\ntext ");
    let mut field = |word| lines.next()?.strip_prefix(word)?.strip_prefix(' ');
    let (pid, name) = field("crash")?.split_once(' ')?;
    let (why, path) = (field("why")?, if is_exec { field("text")? } else { "" });
    if is_exec {
        field("file")?;
    }
    let mut chains: Vec<Chain> = Vec::new();
    for line in lines {
        if line == "in note" {
            continue;
        }
        let (word, address) = line.split_once(" 0x")?;
        let address = u64::from_str_radix(address, 16).ok()?;
        match word {
            "pc" => chains.push(Chain { pc: address, ..Chain::default() }),
            "lr" => chains.last_mut()?.lr = address,
            "at" => chains.last_mut()?.at.push(address),
            _ => return None,
        }
    }
    let mut chains = chains.into_iter();
    let (own, interrupted) = (chains.next()?, chains.next());
    if chains.next().is_some() || interrupted.is_some() != text.contains("\nin note\npc ") {
        return None;
    }
    let pid = pid.parse().ok()?;
    Some(Record { pid, name: name.into(), why: why.into(), text: path.into(), own, interrupted })
}

/// The newest record, which must be of the process `pid`, a child of selftest that has ended
/// with `why`.
#[track_caller]
fn newest(pid: u64, why: &str) -> Record {
    let record = records().pop().unwrap_or_else(|| libr9::exits("selftest: no record of a crash"));
    expect(record.pid == pid && record.why.starts_with(why), "the record of another crash");
    let is_own = ["/bin/selftest", "/boot/bin/selftest"].contains(&record.text.as_str());
    expect(record.name == "selftest" && is_own, "a crash's program");
    record
}

/// The record of a child that does `crashes`, which must end it with a status that starts with
/// `why`.
#[track_caller]
fn crash(why: &str, crashes: impl FnOnce()) -> Record {
    let pid = child(libr9::RFFDG, crashes);
    let status = super::notes::wait_status();
    if !status.starts_with(why) {
        libr9::eprintln!("{status}");
    }
    expect(status.starts_with(why), "a child ended otherwise");
    newest(pid, why)
}

/// Whether `at` are the callers of [`crashes_outer`] in this program, down to its entry.
fn reaches_start(at: &[u64]) -> bool {
    let start = _start as *const () as u64;
    at.len() >= 3
        && at.last().is_some_and(|&last| (start..start + 256).contains(&last))
        && at[..at.len() - 1].iter().all(|last| !(start..start + 256).contains(last))
}

/// A program that faults three calls deep has all three in its record, and who called them.
fn check_calls() {
    let places = &crashes_places;
    // SAFETY: the function keeps the convention, up to a load that ends the process.
    let record = crash("fault: data abort at 0x0 pc ", || unsafe { crashes_outer(0) });
    expect((record.own.pc, record.own.lr) == (places.fault, places.middle), "a fault's place");
    expect(record.own.at.starts_with(&[places.middle, places.outer]), "a fault's callers");
    expect(reaches_start(&record.own.at[2..]), "a fault's callers to the start");
    expect(record.interrupted.is_none(), "a note was handled");
}

/// Whatever a program has in its frame pointer and on its stack, the kernel goes on, and
/// records what was there before that.
fn check_wild() {
    let places = &crashes_places;
    let wild = |fp: u64| {
        // SAFETY: the function ends the process.
        let record = crash("breakpoint", || unsafe { crashes_wild(fp, 0x1234) });
        expect((record.own.pc, record.own.lr) == (places.wild, 0x1234), "a wild program's place");
        record.own.at
    };
    let mut chain = [[0u64; 2]; 3 * FRAMES];
    let first = chain.as_ptr() as u64;
    let top = libr9::args().next().map_or(0, |name| name.as_ptr() as u64 & !0xfff) + 0x1000;
    for fp in [
        0,
        1,
        8,
        first + 4,
        first + 1,
        check as fn() as usize as u64 & !7,
        places as *const Places as u64,
        top - 8,
        top,
        top + 0x1000,
        1 << 47,
        1 << 55 | first,
        0xffff_8000_0000_0000,
        0xffff_8000_0008_0000,
        u64::MAX,
        u64::MAX - 7,
        u64::MAX - 15,
        i64::MAX as u64 - 7,
    ] {
        expect(wild(fp).is_empty(), "a frame record was found where none is");
        chain[1] = [fp, 77];
        black_box(&mut chain);
        expect(wild(first + 16) == [77], "a chain did not end at a wild address");
    }
    for back in [first, first + 16] {
        chain[1] = [back, 78];
        black_box(&mut chain);
        expect(wild(first + 16) == [78], "a chain went down");
    }
    for (i, record) in chain.iter_mut().enumerate() {
        *record = [first + 16 * (i as u64 + 1), i as u64 + 1];
    }
    black_box(&mut chain);
    let whole: Vec<u64> = (1..=FRAMES as u64).collect();
    expect(wild(first) == whole, "a long chain was not cut");
}

/// A program that overflows its stack faults in the function that is entered, and its record
/// has the last calls.
fn check_overflow() {
    // SAFETY: the function writes only below the stack pointer, until that faults.
    let record = crash("fault: data abort at 0x", || unsafe { crashes_deep() });
    let (own, deep) = (record.own, crashes_places.deep);
    let entry = crashes_deep as *const () as u64;
    expect((own.pc, own.lr) == (entry, deep), "an overflow's place");
    expect(own.at == [deep; FRAMES], "an overflow's callers");
}

/// The line in which [`handle`] calls what faults.
pub const HANDLER_CALL: u32 = line!() + 4;

/// A note handler that faults, three calls deep.
extern "C" fn handle(_: *const u8, _: usize) -> ! {
    crash_now();
    libr9::exits("the handler went on")
}

/// The pid and the status of a child that faulted in a note handler, three calls deep there, while
/// a system call was interrupted as deep.
pub fn crash_in_handler() -> (u64, String) {
    let pid = child(libr9::RFFDG, || {
        libr9::notify(Some(handle));
        // SAFETY: the function keeps the convention, and makes a system call.
        unsafe { crashes_outer(LONG_MS) };
    });
    wait_asleep(pid);
    send(pid, "note", "crash");
    let status = super::notes::wait_status();
    expect(status.starts_with("fault: data abort at 0x0 pc "), "a handler did not fault");
    (pid, status)
}

/// A program that faults in a note handler has two chains: that of the handler, and that of what
/// the note interrupted, here a system call.
fn check_handler() {
    let places = &crashes_places;
    let (pid, status) = crash_in_handler();
    let record = newest(pid, &status);
    let own = record.own;
    expect((own.pc, own.lr) == (places.fault, places.middle), "a handler's place");
    expect(own.at.starts_with(&[places.middle, places.outer]), "a handler's callers");
    let handler = handle as *const () as u64;
    let is_handler = |at: &u64| (handler..handler + 256).contains(at);
    expect(own.at.len() == 3 && is_handler(&own.at[2]), "a handler was called by something");
    let Some(interrupted) = record.interrupted else {
        libr9::exits("selftest: a record does not say what the note interrupted")
    };
    let place = (interrupted.pc, interrupted.lr);
    expect(place == (places.slept, places.middle), "the place that a note interrupted");
    expect(interrupted.at.starts_with(&[places.middle, places.outer]), "its callers");
    expect(reaches_start(&interrupted.at[2..]), "its callers to the start");
}

/// A `brk` is a breakpoint, but for the one number that says that a program panicked.
fn check_stray() {
    for (breaks, why) in [
        (crashes_stray as unsafe extern "C" fn() -> !, "breakpoint"),
        (crashes_near, "breakpoint"),
        (crashes_ours, PANIC),
    ] {
        // SAFETY: the function ends the process.
        let record = crash(why, || unsafe { breaks() });
        expect(record.why == why && record.own.pc == breaks as *const () as u64, "a brk's place");
        expect(reaches_start(&record.own.at), "a brk's callers");
    }
}

/// A value that panics when it is printed.
struct Unprintable;

impl core::fmt::Display for Unprintable {
    fn fmt(&self, _: &mut core::fmt::Formatter) -> core::fmt::Result {
        panic!("no such text")
    }
}

/// What a child that does `panics` has written to descriptors 1 and 2, after it ended as one
/// that panicked, with a record.
#[track_caller]
fn last_words(panics: impl FnOnce()) -> String {
    let made = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: a pipe was not made"));
    let (r, w) = made;
    let record = crash(PANIC, || {
        expect(libr9::dup(w, 1) == Some(1) && libr9::dup(w, 2) == Some(2), "a dup");
        panics()
    });
    expect(record.why == PANIC && reaches_start(&record.own.at), "the callers of a panic");
    expect(libr9::close(w), "a close");
    let (mut text, mut piece) = (Vec::new(), [0; 512]);
    while let Some(len) = libr9::read(r, &mut piece).filter(|&len| len > 0) {
        text.extend_from_slice(&piece[..len]);
    }
    expect(libr9::close(r), "a close");
    String::from_utf8(text).unwrap_or_default()
}

/// A program that panics says where and why, writes what it has buffered, and ends with its old
/// status, in a note handler too, and when it can't write or the message panics.
fn check_message() {
    let line = line!() + 3;
    let said = last_words(|| {
        writeln!(libr9::Output::stdout(), "before");
        panic!("the number is {}", black_box(7))
    });
    let place = alloc::format!("crashes.rs:{line}:9: the number is 7\n");
    let (said, is_placed) = said.split_once("before\n").map_or(("", false), |(first, second)| {
        let message = if first.is_empty() { second } else { first };
        (message, message.ends_with(&place))
    });
    expect(said.starts_with("selftest: panicked at ") && is_placed, "the message of a panic");

    let said = last_words(|| {
        let mut out = libr9::Output::stdout();
        writeln!(out, "buffered");
        let numbers = black_box([1, 2, 3]);
        black_box(numbers[black_box(3)]);
    });
    expect(said.contains("the len is 3 but the index is 3\n"), "the message of a bad index");
    expect(said.ends_with("buffered\n"), "a panic lost what was buffered");

    last_words(|| panic!("{Unprintable}"));
    let said = last_words(|| {
        expect(libr9::close(2), "a close");
        panic!("unheard")
    });
    expect(said.is_empty(), "a closed descriptor was written");

    check_stuck_pipes();

    let record = crash(PANIC, || {
        libr9::notify(Some(panic_at_length));
        expect(libr9::close(2), "a close");
        let own = libr9::own_pid().unwrap_or(0);
        send(own, "note", "crash");
        libr9::exits("no note came")
    });
    let interrupted = record.interrupted.map(|chain| chain.at);
    expect(interrupted.is_some_and(|at| reaches_start(&at)), "a panic in a handler");
}

/// A program that panics ends so though nobody reads its message, whether the other end of the
/// pipe is closed or only never read, and though it has buffered output for that pipe too.
fn check_stuck_pipes() {
    let stuck = |is_read_end_open: bool, len: usize| {
        let record = crash(PANIC, || {
            libr9::notify(None);
            let (r, w) = libr9::pipe().unwrap_or_else(|| libr9::exits("no pipe"));
            expect(libr9::dup(w, 1) == Some(1) && libr9::dup(w, 2) == Some(2), "a dup");
            expect(is_read_end_open || libr9::close(r), "a close");
            let mut out = libr9::Output::stdout();
            writeln!(out, "never read");
            panic!("{:len$}", black_box(1))
        });
        let is_whole = record.interrupted.is_none() && reaches_start(&record.own.at);
        expect(is_whole, "the callers of a panic that nobody hears");
    };
    stuck(false, 1);
    stuck(true, MORE_THAN_A_PIPE);
    check_stuck_handler(false);
    check_stuck_handler(true);
}

/// A note handler that panics with a long message.
extern "C" fn panic_at_length(_: *const u8, _: usize) -> ! {
    panic!("{:1$}", black_box(1), MORE_THAN_A_PIPE)
}

/// So does one that panics in a note handler.  What it says is written after its end, as far as
/// somebody reads it.
fn check_stuck_handler(is_read: bool) {
    let made = libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: a pipe was not made"));
    let (r, w) = made;
    if !is_read {
        expect(libr9::close(r), "a close");
    }
    let record = crash(PANIC, || {
        libr9::notify(Some(panic_at_length));
        expect(libr9::dup(w, 2) == Some(2) && libr9::close(w), "a dup");
        send(libr9::own_pid().unwrap_or(0), "note", "crash");
        libr9::exits("no note came")
    });
    expect(record.interrupted.is_some(), "a stuck panic in a handler");
    expect(libr9::close(w), "a close");
    if is_read {
        let (mut len, mut piece) = (0, [0; 512]);
        while let Some(n) = libr9::read(r, &mut piece).filter(|&n| n > 0) {
            len += n;
        }
        expect(len > MORE_THAN_A_PIPE && libr9::close(r), "the message of a panic in a handler");
    }
}

/// C's `abort` ends a program as a panic does.
fn check_c() {
    let ran = capture("/boot/bin/chello", &["abort"], b"");
    ran.expect_error("", "chello: abort\n", PANIC);
    let record = records().pop().filter(|record| record.pid == ran.pid);
    let is_right = |record: Record| {
        record.text == "/boot/bin/chello" && record.why == PANIC && record.own.at.len() >= 4
    };
    expect(record.is_some_and(is_right), "the record of an abort");
}

/// The last 8 are kept, in order.  An end that is no fault leaves none, and `clear` forgets
/// them.
fn check_kept() {
    write_file("/proc/crash", b"clear\n");
    expect(records().is_empty(), "crashes were not forgotten");
    child(libr9::RFFDG, || libr9::exits("fault: not one"));
    collect("fault: not one");
    let pid = child(libr9::RFFDG, || {
        libr9::sleep(LONG_MS);
    });
    wait_asleep(pid);
    expect(write_ctl(pid, b"kill"), "a kill failed");
    collect("killed");
    expect(records().is_empty(), "an end that is no fault was recorded");
    // SAFETY: the function ends the process.
    let pids = [(); KEPT + 3].map(|()| crash("breakpoint", || unsafe { crashes_stray() }).pid);
    let kept: Vec<u64> = records().iter().map(|record| record.pid).collect();
    expect(kept == pids[3..], "other crashes were kept");
    let file = libr9::File::open("/proc/crash", libr9::ORDWR);
    let refused = file.and_then(|file| file.write(b"forget"));
    expect(refused.is_err() && records().len() == KEPT, "a wrong message did something");
    write_file("/proc/crash", b"clear");
    expect(records().is_empty(), "crashes were not forgotten");
}
