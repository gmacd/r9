//! The checks of a process that goes on for one instruction at a time.

use core::arch::global_asm;
use core::sync::atomic::{AtomicU64, Ordering};

use super::breaks::{brk, expect_written, memory, set_registers};
use super::harness::expect;
use super::inspect::{PC, SP, registers};
use super::interrupt::child;
use super::notes::collect;
use super::stops::{expect_reason, expect_refused, expect_sent};

/// How many instructions are done one by one.  That takes longer than a tick of the clock.
const STEPS: usize = 2000;

/// The numbers of the system calls.
const SLEEP: u64 = 4;
const EXEC: u64 = 17;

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
    ".popsection",
    sleep = const SLEEP,
);

unsafe extern "C" {
    /// Count in x9 and sleep, for ever.
    fn steps_walk() -> !;
    /// Do a system call, whose number is in x8.
    fn steps_call();
}

/// Run every check.
pub fn check() {
    check_a_walk();
    check_a_note();
    check_an_exec();
    libr9::println!("steps: ok");
}

/// Wait until the process `pid`, which may be asleep in a call, has come to the stop it is to make.
#[track_caller]
fn wait_stopped(pid: u64) {
    loop {
        let found = libr9::process(pid).ok().flatten().expect("a process ended");
        if found.state == "Stopped" {
            return;
        }
        libr9::sleep(1);
    }
}

/// Have the process `pid` do one instruction, and give the registers that it has then.
#[track_caller]
fn step(pid: u64) -> [u64; 34] {
    expect_sent(pid, "step");
    wait_stopped(pid);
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
