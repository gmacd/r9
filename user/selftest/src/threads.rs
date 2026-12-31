//! The checks of processes that share their memory.
//!
//! What such a process runs here is a function that uses no heap, prints nothing and ends with the
//! bare system call, since the library is made for one process.

use core::arch::{asm, naked_asm};

use super::harness::expect;
use super::inspect::segments;
use super::interrupt::wait_asleep;
use super::notes::{collect, wait_status};
use super::*;

/// The numbers of the system calls that a member makes.
const EXITS: u64 = 0;
const RFORK: u64 = 1;
const AWAIT: u64 = 2;
const SLEEP: u64 = 4;
const PREAD: u64 = 8;
const PWRITE: u64 = 9;
const EXEC: u64 = 17;

/// The lengths of the smallest and the largest stack.
const SMALL: usize = 16 * 1024;
const LARGE: usize = 2 * 1024 * 1024;

/// How many [`stress`] starts, how many of them are there at once, and after how many the program
/// is copied.
const MANY: usize = 10_000;
const AT_ONCE: usize = 8;
const COPIED: usize = 250;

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
    check_overflow();
    check_first_ends();
    check_exec();
    check_fork();
    check_read();
    expect(stacks() == 0, "a stack is left");
    libr9::println!("threads: ok");
}

/// Make the system call `number`.
fn call(number: u64, args: [usize; 4]) -> usize {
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
fn end(status: &str) -> ! {
    loop {
        call(EXITS, [status.as_ptr() as usize, status.len(), 0, 0]);
    }
}

/// Start a member at `entry`, and return its pid.
#[track_caller]
fn start(entry: extern "C" fn(usize) -> !, stack_len: usize, arg: usize) -> u64 {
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

/// Put the stack pointer where the argument says, and use more stack than there is.
#[unsafe(naked)]
extern "C" fn overflow(_at: usize) -> ! {
    naked_asm!("mov x1, sp", "str x1, [x0]", "1:", "str xzr, [sp, #-16]!", "b 1b")
}

/// A member that overflows its stack faults right below it, and the others go on.
fn check_overflow() {
    start(wait_for_byte, SMALL, 0);
    let pid = start(overflow, SMALL, WORD.as_ptr() as usize);
    let status = wait_status();
    let last = WORD.load(Ordering::Relaxed) as usize - SMALL - 16;
    let why = alloc::format!("fault: data abort at {last:#x} pc ");
    expect(status.starts_with(&why), &status);
    let kept = libr9::process(pid).unwrap_or_else(|err| libr9::fail("/proc", err));
    expect(kept.is_none(), "a member was kept");
    expect(stacks() == 1, "the stack of a member that faulted");
    tell_byte();
    collect("told");
}

/// Wait until [`WORD`] is odd, and end.
extern "C" fn wait_for_byte(_: usize) -> ! {
    while WORD.load(Ordering::Acquire) % 2 == 0 {
        call(SLEEP, [1, 0, 0, 0]);
    }
    end("told")
}

fn tell_byte() {
    WORD.store(1, Ordering::Release);
}

/// Wait until [`WORD`] is odd, make it even, and write it to a pipe.
extern "C" fn outlive(at: usize) -> ! {
    while WORD.load(Ordering::Acquire) % 2 == 0 {
        call(SLEEP, [1, 0, 0, 0]);
    }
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
        tell_byte();
        libr9::exits("first")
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
