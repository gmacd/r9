//! The checks of the floating-point and vector registers: each program has its own,
//! whatever others run in between, a fork copies them, a note handler leaves them, and a
//! new program has none of the old one's.

use core::arch::asm;

use super::harness::expect;
use super::*;

/// The calls a check makes with its registers full, which the library's own functions
/// would not leave alone.
const RFORK: u64 = 1;
const SLEEP: u64 = 4;

/// The children that compute at once, more than there are CPUs, and the times each fills its
/// registers.
const CHILDREN: u64 = 8;
const ROUNDS: u64 = 8;

/// The turns a child waits with its registers full, which is a tick or more.
const HOLD_TURNS: u64 = 30_000_000;

/// How soon the note comes that interrupts a child with its registers full.
const SOON_MS: u64 = 2;

/// The seeds of what a program has in its registers when a note comes, and when it execs.
const NOTED: u64 = 101;
const REPLACED: u64 = 102;

/// The argument with which the program only does [`check_new`].
pub const NEW: &str = "vectors";

/// Where the rounding mode is in the control register.
const ROUNDING_SHIFT: u64 = 22;

/// The notes the handler has had that found its registers clean.
static CLEAN: AtomicU64 = AtomicU64::new(0);

/// The code that writes every register to a [`Registers`] at `to`, by way of `word`.
macro_rules! store {
    () => {
        "stp q0, q1, [{to}]
         stp q2, q3, [{to}, #32]
         stp q4, q5, [{to}, #64]
         stp q6, q7, [{to}, #96]
         stp q8, q9, [{to}, #128]
         stp q10, q11, [{to}, #160]
         stp q12, q13, [{to}, #192]
         stp q14, q15, [{to}, #224]
         stp q16, q17, [{to}, #256]
         stp q18, q19, [{to}, #288]
         stp q20, q21, [{to}, #320]
         stp q22, q23, [{to}, #352]
         stp q24, q25, [{to}, #384]
         stp q26, q27, [{to}, #416]
         stp q28, q29, [{to}, #448]
         stp q30, q31, [{to}, #480]
         mrs {word}, fpcr
         str {word}, [{to}, #512]
         mrs {word}, fpsr
         str {word}, [{to}, #520]"
    };
}

/// All that a program has in these registers.
#[derive(Clone, Copy, PartialEq)]
#[repr(C, align(16))]
struct Registers {
    vectors: [[u64; 2]; 32],
    control: u64,
    status: u64,
}

impl Registers {
    /// Every register with a value of its own, which differs for each `seed`.
    fn filled(seed: u64) -> Registers {
        let value = |at: usize| (seed << 32 | at as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        Registers {
            vectors: core::array::from_fn(|at| [value(2 * at), value(2 * at + 1)]),
            control: (seed % 4) << ROUNDING_SHIFT,
            status: 1 << (seed % 5),
        }
    }

    /// What the registers hold now.
    #[inline(always)]
    fn now() -> Registers {
        let mut now = Registers { vectors: [[0; 2]; 32], control: 0, status: 0 };
        // SAFETY: the code only writes this value, whose layout it follows.
        unsafe {
            asm!(store!(), to = in(reg) &raw mut now, word = out(reg) _, options(nostack));
        }
        now
    }

    /// Whether any register holds what `other` has there and a program that starts has
    /// not.  The compiler may have used some of them since.
    fn has_any_of(&self, other: &Registers) -> bool {
        let is_same = self.vectors.iter().zip(&other.vectors).any(|(ours, theirs)| ours == theirs);
        is_same || self.control != 0 || self.status != 0
    }

    /// Load these, take `turns` turns of a loop, make the system call `call` with
    /// `arg`, and return what the registers hold then and what the call returned.
    fn hold(&self, turns: u64, call: u64, arg: u64) -> (Registers, u64) {
        let mut after = *self;
        let mut result = arg;
        // SAFETY: the code reads this value and writes `after`, whose layouts it
        // follows, and puts the control register back to what a program starts with.
        unsafe {
            asm!(
                "ldp q0, q1, [{from}]",
                "ldp q2, q3, [{from}, #32]",
                "ldp q4, q5, [{from}, #64]",
                "ldp q6, q7, [{from}, #96]",
                "ldp q8, q9, [{from}, #128]",
                "ldp q10, q11, [{from}, #160]",
                "ldp q12, q13, [{from}, #192]",
                "ldp q14, q15, [{from}, #224]",
                "ldp q16, q17, [{from}, #256]",
                "ldp q18, q19, [{from}, #288]",
                "ldp q20, q21, [{from}, #320]",
                "ldp q22, q23, [{from}, #352]",
                "ldp q24, q25, [{from}, #384]",
                "ldp q26, q27, [{from}, #416]",
                "ldp q28, q29, [{from}, #448]",
                "ldp q30, q31, [{from}, #480]",
                "ldr {word}, [{from}, #512]",
                "msr fpcr, {word}",
                "ldr {word}, [{from}, #520]",
                "msr fpsr, {word}",
                "2: subs {turns}, {turns}, #1",
                "b.hi 2b",
                "svc #0",
                store!(),
                "msr fpcr, xzr",
                from = in(reg) self,
                to = in(reg) &raw mut after,
                turns = inout(reg) turns => _,
                word = out(reg) _,
                inout("x0") result,
                in("x8") call,
                out("v0") _, out("v1") _, out("v2") _, out("v3") _,
                out("v4") _, out("v5") _, out("v6") _, out("v7") _,
                out("v8") _, out("v9") _, out("v10") _, out("v11") _,
                out("v12") _, out("v13") _, out("v14") _, out("v15") _,
                out("v16") _, out("v17") _, out("v18") _, out("v19") _,
                out("v20") _, out("v21") _, out("v22") _, out("v23") _,
                out("v24") _, out("v25") _, out("v26") _, out("v27") _,
                out("v28") _, out("v29") _, out("v30") _, out("v31") _,
                options(nostack),
            );
        }
        (after, result)
    }
}

/// Run every check.
pub fn check() {
    check_apart();
    check_fork();
    check_note();
    check_exec();
    check_maths();
    libr9::println!("vectors: ok");
}

/// Make a child that does `work` and ends with the status it returns.
fn child(work: impl FnOnce() -> &'static str) {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(libr9::Forked::Child) => libr9::exits(work()),
        Ok(libr9::Forked::Parent(_)) => {}
        Err(err) => libr9::fail("fork", err),
    }
}

/// Wait for a child, which must end well.
fn collect() {
    let status = libr9::wait().unwrap_or_else(|err| libr9::fail("wait", err)).status;
    if !status.is_empty() {
        libr9::eprintln!("selftest: vectors: {status}");
    }
    expect(status.is_empty(), "a check of vectors failed");
}

/// Programs that have their registers full at once, and wait in a loop and in a call,
/// find in them what they put there.
fn check_apart() {
    for seed in 1..=CHILDREN {
        child(move || {
            for round in 0..ROUNDS {
                let full = Registers::filled(seed + CHILDREN * round);
                let turns = if round % 2 == 0 { HOLD_TURNS } else { 1 };
                if full.hold(turns, SLEEP, round % 3).0 != full {
                    return "registers changed";
                }
            }
            ""
        });
    }
    (0..CHILDREN).for_each(|_| collect());
}

/// A child of a fork starts with its parent's registers, and both keep theirs.
fn check_fork() {
    let full = Registers::filled(100);
    let (after, pid) = full.hold(1, RFORK, libr9::RFPROC | libr9::RFFDG);
    if pid == 0 {
        libr9::exits(if after == full { "" } else { "a fork lost registers" })
    }
    expect(after == full, "a fork changed its parent's registers");
    collect();
}

/// Handle a note by looking for registers with what the program has in them, and then
/// changing them all.
fn dirty(_: &str) -> bool {
    let is_clean = !Registers::now().has_any_of(&Registers::filled(NOTED));
    CLEAN.fetch_add(is_clean.into(), Ordering::Relaxed);
    Registers::filled(200).hold(1, SLEEP, 0);
    true
}

/// A note handler that uses the registers changes none of the program's.
fn check_note() {
    child(|| {
        libr9::notify(None);
        if !libr9::on_note(dirty) {
            return "no room for a handler";
        }
        let full = Registers::filled(NOTED);
        while CLEAN.load(Ordering::Relaxed) < 3 {
            libr9::alarm(SOON_MS);
            if full.hold(HOLD_TURNS, SLEEP, 0).0 != full {
                return "a note changed registers";
            }
        }
        ""
    });
    collect();
}

/// A program that takes the place of another has none of its registers.
fn check_exec() {
    child(|| {
        Registers::filled(REPLACED).hold(1, SLEEP, 0);
        libr9::exec("/boot/bin/selftest", &[NEW]);
        "no exec"
    });
    collect();
}

/// End as a program that has just started, and that [`check_exec`] made.
#[inline(always)]
pub fn check_new() -> ! {
    let has_old = Registers::now().has_any_of(&Registers::filled(REPLACED));
    libr9::exits(if has_old { "a new program has old registers" } else { "" })
}

/// The compiler's own floating point gives the right sums.
fn check_maths() {
    let halves: [f32; 64] = core::array::from_fn(|at| black_box(at as f32) * 0.5);
    let sum: f32 = halves.iter().map(|half| half * half).sum();
    expect(sum == 21_336.0, "a sum of squares is wrong");
    let third = black_box(1.0f64) / black_box(3.0);
    expect(third.to_bits() == 0x3fd5_5555_5555_5555, "a third is wrong");
}
