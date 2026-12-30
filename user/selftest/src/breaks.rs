//! The checks of what a debugger writes to a stopped process, and of breakpoints.

use core::arch::global_asm;
use core::sync::atomic::{AtomicU64, Ordering};

use super::harness::expect;
use super::inspect::{PC, open, registers};
use super::interrupt::child;
use super::notes::{collect, wait_status};
use super::stops::{expect_reason, expect_refused, expect_sent, last_error, may_send, until_gone};
use super::*;

/// The instruction `brk` with the number `number`.
pub(super) const fn brk(number: u32) -> u32 {
    0xd420_0000 | number << 5
}

/// Where the return address and the state are among the registers, and the flags and the exception
/// level in the state.
const LINK: usize = 30;
const STATE: usize = 33;
const FLAGS: u64 = 0xf000_0000;
const LEVEL: u64 = 0x1f;

/// The errors of a write to a process that others stop, start and kill.
const REFUSED: [&str; 3] = ["process not stopped", "process is running", "process does not exist"];

/// The processes in [`stress`] that have children, how many each has, and those that write to them.
const PARENTS: usize = 3;
const ROUNDS: usize = 8;
const WRITERS: usize = 3;

/// What a process that spins has counted, and whether it is to fork, by the numbers below.
static COUNT: AtomicU64 = AtomicU64::new(0);
static FORK: AtomicU64 = AtomicU64::new(0);
const WANTED: u64 = 1;
const DONE: u64 = 2;

global_asm!(
    r#".pushsection .text.breaks, "ax", %progbits"#,
    ".balign 4",
    ".globl breaks_turn",
    ".type breaks_turn, %function",
    "breaks_turn:",
    "add x0, x0, #1",
    "ret",
    ".size breaks_turn, . - breaks_turn",
    ".popsection",
);

unsafe extern "C" {
    /// One more than `count`.
    safe fn breaks_turn(count: u64) -> u64;
}

/// The address of the instruction that the breakpoint is for.
fn turn() -> u64 {
    breaks_turn as *const () as u64
}

/// Run every check but the stress.
pub fn check() {
    check_a_breakpoint();
    check_the_vectors();
    check_a_panic();
    libr9::println!("breaks: ok");
}

/// Count for ever, and have a child count too when that is wanted.
fn spin() -> ! {
    loop {
        if FORK.load(Ordering::Relaxed) == WANTED {
            child(0, || {
                (0..100).for_each(|n| _ = breaks_turn(n));
                libr9::exits("")
            });
            FORK.store(if wait_status().is_empty() { DONE } else { 0 }, Ordering::Relaxed);
        }
        COUNT.store(breaks_turn(COUNT.load(Ordering::Relaxed)), Ordering::Relaxed);
    }
}

/// Write `bytes` at `at` in the file `name` of the process `pid`.
fn write(pid: u64, name: &str, at: u64, bytes: &[u8]) -> Result<(), String> {
    let fd = libr9::open(&alloc::format!("/proc/{pid}/{name}"), libr9::ORDWR);
    let fd = fd.ok_or_else(last_error)?;
    let written = libr9::pwrite(fd, bytes, at as i64).ok_or_else(last_error);
    _ = libr9::close(fd);
    written.map(|len| expect(len == bytes.len(), "a write was short"))
}

#[track_caller]
pub(super) fn expect_written(pid: u64, name: &str, at: u64, bytes: &[u8]) {
    if let Err(err) = write(pid, name, at, bytes) {
        libr9::eprintln!("selftest: breaks: {name}: {err}");
        expect(false, "a write was refused");
    }
}

/// The `N` bytes at `at` in the memory of the process `pid`, which is stopped.
#[track_caller]
pub(super) fn memory<const N: usize>(pid: u64, at: u64) -> [u8; N] {
    let mut bytes = [0; N];
    expect(libr9::pread(open(pid, "mem").fd(), &mut bytes, at as i64) == Some(N), "no memory");
    bytes
}

fn word(pid: u64, of: &AtomicU64) -> u64 {
    u64::from_le_bytes(memory(pid, of.as_ptr() as u64))
}

pub(super) fn set_registers(pid: u64, registers: &[u64; 34]) {
    let bytes: Vec<u8> = registers.iter().flat_map(|word| word.to_le_bytes()).collect();
    expect_written(pid, "regs", 0, &bytes);
}

/// Have the process `pid` go on to its breakpoint, and give the registers that it has there.
#[track_caller]
fn to_breakpoint(pid: u64) -> [u64; 34] {
    expect_sent(pid, "startstop");
    expect_reason(pid, " breakpoint");
    let found = registers(pid);
    expect(found[PC] == turn(), "it stopped at another place");
    found
}

/// A breakpoint in one of two processes of the same program stops that one alone, each time.  It
/// goes on with the registers that it is given, and the flags are all that is taken of a state.
/// Its child runs on.  Without a breakpoint it runs as before, and with one that nobody waits for
/// it ends.
fn check_a_breakpoint() {
    let [pid, other] = [(); 2].map(|()| child(0, || spin()));
    libr9::sleep(5);
    expect(write(other, "mem", turn(), &[0; 4]) == Err(REFUSED[0].into()), "a write while it runs");
    [pid, other].iter().for_each(|&pid| expect_sent(pid, "stop"));
    let whole: [u8; 4] = memory(pid, turn());
    let before = word(other, &COUNT);
    expect(before > 0 && word(pid, &COUNT) > 0, "they don't count");

    expect_written(pid, "mem", turn(), &brk(1).to_le_bytes());
    expect(memory(pid, turn()) == brk(1).to_le_bytes(), "the breakpoint isn't there");
    expect(memory(other, turn()) == whole, "another process has the breakpoint");
    expect_sent(other, "start");

    let mut found = to_breakpoint(pid);
    let state = found[STATE];
    (found[0], found[PC], found[STATE]) = (5000, turn() + 4, !0);
    set_registers(pid, &found);
    expect(registers(pid)[STATE] == state | FLAGS && state & LEVEL == 0, "another state");
    found = to_breakpoint(pid);
    expect(found[0] == 5000 && word(pid, &COUNT) == 5000, "it went on with other registers");

    expect_written(pid, "mem", FORK.as_ptr() as u64, &WANTED.to_le_bytes());
    found[PC] = found[LINK];
    set_registers(pid, &found);
    to_breakpoint(pid);
    expect(word(pid, &FORK) == DONE, "a child came to the breakpoint of its parent");

    expect_sent(other, "stop");
    expect(word(other, &COUNT) > before && word(other, &FORK) == 0, "the other stood still");
    expect_written(pid, "mem", turn(), &whole);
    expect_sent(pid, "start");
    libr9::sleep(5);
    expect_sent(pid, "stop");
    expect_reason(pid, " stop");
    expect(word(pid, &COUNT) > 5000, "it doesn't go on without the breakpoint");

    expect_written(pid, "mem", turn(), &brk(1).to_le_bytes());
    expect_sent(pid, "start");
    collect("breakpoint");
    expect_refused(pid, "start", "process not stopped");
    expect_sent(pid, "kill");
    expect_sent(other, "kill");
    collect("killed");
}

/// The vector registers and their status and control are written, and are the program's own.
fn check_the_vectors() {
    let pid = child(0, || spin());
    expect_sent(pid, "stop");
    let mut words: [u64; 66] = core::array::from_fn(|i| 0x0101_0101_0101_0101 * (i as u64 + 1));
    (words[64], words[65]) = (0x0800_0000, 0x00c0_0000);
    let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
    expect_written(pid, "fpregs", 0, &bytes);
    for _ in 0..3 {
        let mut found = [0; 66 * 8];
        let len = libr9::pread(open(pid, "fpregs").fd(), &mut found, 0);
        expect(len == Some(found.len()) && found[..] == bytes, "other vector registers");
        expect_sent(pid, "start");
        libr9::sleep(5);
        expect_sent(pid, "stop");
    }
    expect_sent(pid, "kill");
    collect("killed");
}

/// The instruction of a panic ends a process also when somebody waits for a stop.
fn check_a_panic() {
    let pid = child(0, || spin());
    expect_sent(pid, "stop");
    expect_written(pid, "mem", turn(), &brk(super::crashes::PANIC_TRAP.into()).to_le_bytes());
    expect_sent(pid, "startstop");
    collect("panic");
    _ = may_send(pid, "kill");
}

/// Processes that write breakpoints into others and take them out, while those compute, fork and
/// end, and are killed.  One whose breakpoint nobody waits for ends with it.
pub fn stress() {
    let parents: [u64; PARENTS] = core::array::from_fn(|_| {
        child(0, || {
            (0..ROUNDS).for_each(live);
            libr9::exits("")
        })
    });
    for own in 0..WRITERS + 1 {
        child(0, || {
            until_gone(&parents, |pid, turn| match own {
                WRITERS => _ = may_send(pid, "start"),
                _ => bother(pid, turn + own),
            });
            libr9::exits("")
        });
    }
    (0..PARENTS + WRITERS + 1).for_each(|_| collect(""));
}

/// Have a child that counts, forks and counts again.
fn live(round: usize) {
    child(libr9::RFFDG, || {
        let count = || (0..(round as u64 + 1) * 100_000).fold(0, |n, _| breaks_turn(n));
        let whole = count();
        let own = child(0, || {
            expect(count() == whole, "a child counted wrong");
            libr9::exits("")
        });
        expect(count() == whole, "it counted wrong");
        _ = (own, wait_status());
        libr9::exits("")
    });
    let status = wait_status();
    if !["", "killed", "breakpoint"].contains(&status.as_str()) {
        libr9::eprintln!("selftest: breaks: {status}");
        expect(false, "a process with breakpoints ended otherwise");
    }
}

/// Stop the process `pid` at a breakpoint and take that out again, or kill it.
fn bother(pid: u64, number: usize) {
    if number.is_multiple_of(17) {
        _ = may_send(pid, "kill");
        return;
    }
    let may_write = |bytes: [u8; 4]| match write(pid, "mem", turn(), &bytes) {
        Ok(()) => true,
        Err(err) => {
            expect(REFUSED.contains(&err.as_str()), "a write failed");
            false
        }
    };
    // SAFETY: the instruction is in the text of this program, which can be read.
    let whole = unsafe { (turn() as *const [u8; 4]).read() };
    if may_send(pid, "stop") && may_write(brk(1).to_le_bytes()) && may_send(pid, "startstop") {
        _ = may_write(whole) && may_send(pid, "step") && may_send(pid, "step");
    }
    _ = may_send(pid, "start");
}
