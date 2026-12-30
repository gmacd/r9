//! The check that a panic stops every CPU, whatever it does: `cargo xtask stop-check`.
//!
//! The message of a panic comes out whole even when others run on, so this looks at the CPUs
//! themselves, through QEMU's gdb stub.  It boots the kernel and has the shell compute without
//! end.  Then one CPU runs a user process and others idle, of which one has its timer
//! turned off, so that it takes no tick any more, and one is made to fail.  Within
//! [`STOP`] each of the others must be where a CPU stops for good.
//!
//! It also looks at the stack that a panic prints, each time with a machine of its own: that has
//! names when a lock is held or the stack has overflowed, and a damaged stack or a second panic
//! doesn't keep the kernel from coming to its end.

use crate::{
    Result,
    gdb::{Gdb, State},
    llvm_tool,
};
use std::{
    fs,
    io::{Read, Write},
    ops::Range,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex},
    thread::sleep,
    time::{Duration, Instant},
};

/// How long the boot may take, and then the CPUs to be as they should before the failure, and
/// after it.
const BOOT: Duration = Duration::from_secs(240);
const SETTLE: Duration = Duration::from_secs(60);
const STOP: Duration = Duration::from_secs(20);

/// How long the machine goes on between two looks.
const PAUSE: Duration = Duration::from_millis(20);

/// What the kernel prints before the shell, and what the shell is told.
const READY: &str = "init: starting rc";
const COMPUTE: &[u8] = b"while(~ a a) x=a\n";

/// `msr cntv_ctl_el0, xzr` and `b .`: turn the timer off and stay.
const QUIET: [u32; 2] = [0xd51b_e33f, 0x1400_0000];
/// `udf #0`, an exception that the kernel does not go on from.
const FAIL: u32 = 0;

/// The bit of PSTATE that masks interrupts, and those that are 0 in user mode.
const MASKED: u32 = 1 << 7;
const MODE: u32 = 0x1f;

/// Where the check's functions of the kernel are.
#[derive(Debug, PartialEq)]
struct Places {
    /// The code of the first steps of the boot, which nothing runs again.
    start: u64,
    idle: Range<u64>,
    stop: Range<u64>,
    /// The switch to another process, which comes with the lock of the processes held.
    switch: u64,
    /// The handler of interrupts, what every exception runs through before, and the loop of a CPU
    /// that has nothing to do.
    interrupt: u64,
    entry: Range<u64>,
    scheduler: Range<u64>,
    /// What panics without memory.
    panic: u64,
    /// What prints the stack.
    print: u64,
}

/// The bits of an address within a kernel stack and the guard below it, and one in the guard.
const SLOT: u64 = 0x7fff;
const IN_GUARD: u64 = 0x2000;

/// The keys that reset the machine, and what the kernel says to them, on a machine that it can
/// reset and on another.
const RESET: &[u8] = b"\x14\x14r";
const RESET_SAID: [&str; 2] = ["console: resetting", "console: can't reset"];

/// A way to fail, and what is printed then, in this order.
struct Case {
    name: &'static str,
    /// What the shell is told before.
    keys: &'static [u8],
    /// Have a CPU, which is idle and in this state, fail, or another.
    fail: fn(&mut Gdb, &Places, usize, State) -> Result<()>,
    expected: &'static [&'static str],
    /// Whether the stack ends with the last of these.
    is_all: bool,
    /// Whether the kernel listens to the reset keys then.  If not, the CPU must have stopped.
    resets: bool,
}

const CASES: [Case; 8] = [
    Case {
        name: "a lock is held",
        keys: b"",
        fail: |gdb, places, _, _| gdb.write(places.switch, &FAIL.to_le_bytes()),
        expected: &[
            "panic: Unhandled synchronous exception from EL1",
            "stack:",
            "    aarch64::swtch::swtch+0x0",
            " perhaps port/src/proc/sched.rs:",
        ],
        is_all: false,
        resets: true,
    },
    Case {
        name: "it is in the handler of an interrupt of the kernel",
        keys: b"",
        fail: |gdb, places, _, _| fail_in_interrupt(gdb, places, Interrupted::Idle),
        expected: &[
            "panic: Unhandled synchronous exception from EL1",
            "stack:",
            "    aarch64::gic::irq+0x0",
            "    aarch64::trap::entry::trap_entry+0x",
            "  in an exception, which interrupted",
            "    port::proc::",
        ],
        is_all: false,
        resets: true,
    },
    Case {
        name: "it is in the handler of an interrupt of a program",
        keys: COMPUTE,
        fail: |gdb, places, _, _| fail_in_interrupt(gdb, places, Interrupted::Program),
        expected: &[
            "panic: Unhandled synchronous exception from EL1",
            "stack:",
            "    aarch64::gic::irq+0x0",
            "    aarch64::trap::entry::trap_entry+0x",
        ],
        is_all: true,
        resets: true,
    },
    Case {
        name: "it is the code that panics",
        keys: b"",
        fail: |gdb, places, cpu, _| gdb.set_pc(cpu, places.panic),
        expected: &[
            "oom",
            "stack:",
            "aarch64::fatal::die+0x",
            "aarch64::runtime::",
            "port::proc::",
        ],
        is_all: false,
        resets: true,
    },
    Case {
        name: "the stack has overflowed",
        keys: b"",
        fail: |gdb, places, cpu, state| {
            gdb.set_sp(cpu, state.sp & !SLOT | IN_GUARD)?;
            fail_at_start(gdb, places, cpu)
        },
        expected: &["panic: kernel stack overflow", "stack:", "    port::proc::"],
        is_all: false,
        resets: true,
    },
    Case {
        name: "x29 points into the guard",
        keys: b"",
        fail: |gdb, places, cpu, state| {
            gdb.set_fp(cpu, state.sp & !SLOT | IN_GUARD)?;
            fail_at_start(gdb, places, cpu)
        },
        expected: &["panic: Unhandled", "stack:", "    the stack is damaged: no record at 0x"],
        is_all: false,
        resets: true,
    },
    Case {
        name: "x29 points to a stack that isn't there",
        keys: b"",
        fail: |gdb, places, cpu, state| {
            gdb.set_fp(cpu, (state.sp & !SLOT) + 40 * (SLOT + 1) + 0x4100)?;
            fail_at_start(gdb, places, cpu)
        },
        expected: &["panic: Unhandled", "stack:", "    the stack is damaged: no record at 0x"],
        is_all: false,
        resets: true,
    },
    Case {
        name: "printing the stack fails",
        keys: b"",
        fail: |gdb, places, cpu, _| {
            gdb.write(places.print, &FAIL.to_le_bytes())?;
            fail_at_start(gdb, places, cpu)
        },
        expected: &["panic: Unhandled", "panic: fatal path re-entered", "panic: Unhandled"],
        is_all: false,
        resets: false,
    },
];

/// Have the CPU `cpu` fail at once.
fn fail_at_start(gdb: &mut Gdb, places: &Places, cpu: usize) -> Result<()> {
    gdb.write(places.start, &FAIL.to_le_bytes())?;
    gdb.set_pc(cpu, places.start)
}

/// What an interrupt came in the middle of.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Interrupted {
    /// The loop of a CPU that has nothing to do.
    Idle,
    Program,
    /// Anything else of the kernel.
    Kernel,
}

/// Where the interrupted x30 and SPSR_EL1 are in what a trap saves, in words from its x29.
const SAVED_LR: usize = 1;
const SAVED_PSTATE: usize = 6;

/// What the interrupt came in the middle of whose handler `cpu` is about to start, with x29 at `fp`.
/// The records of the stack lead to what [`Places::entry`] saved.
fn interrupted(gdb: &mut Gdb, places: &Places, cpu: usize, mut fp: u64) -> Result<Interrupted> {
    for _ in 0..4 {
        let [older, lr] = gdb.read(cpu, fp)?;
        if places.entry.contains(&lr) {
            let saved: [u64; SAVED_PSTATE + 1] = gdb.read(cpu, older)?;
            return Ok(match saved[SAVED_PSTATE] & u64::from(MODE) {
                0 => Interrupted::Program,
                _ if places.scheduler.contains(&saved[SAVED_LR]) => Interrupted::Idle,
                _ => Interrupted::Kernel,
            });
        }
        fp = older;
    }
    Err(format!("cpu {cpu} handles an interrupt without an exception").into())
}

/// Have a CPU fail at the start of the handler of an interrupt that came in the middle of `wanted`.
/// Each interrupt is looked at, as those of one CPU can always come just before those of another.
/// The others stand still while the handler has the instruction that fails, so none of
/// them fails instead.
fn fail_in_interrupt(gdb: &mut Gdb, places: &Places, wanted: Interrupted) -> Result<()> {
    let start = Instant::now();
    while start.elapsed() < SETTLE {
        gdb.run_to(places.interrupt)?;
        let states = gdb.states()?;
        for (cpu, state) in states.iter().enumerate().filter(|(_, s)| s.pc == places.interrupt) {
            if interrupted(gdb, places, cpu, state.fp)? != wanted {
                gdb.step(cpu)?;
                continue;
            }
            let [code] = gdb.read(cpu, places.interrupt)?;
            gdb.write(places.interrupt, &FAIL.to_le_bytes())?;
            gdb.step(cpu)?;
            gdb.write(places.interrupt, &code.to_le_bytes())?;
            return match gdb.states()?[cpu].pc {
                pc if pc == places.interrupt => Err(format!("cpu {cpu} did not fail").into()),
                _ => Ok(()),
            };
        }
    }
    Err(format!("no interrupt came in the middle of {wanted:?}").into())
}

impl Places {
    /// The places in `symbols`, what `nm` prints: the address, the size if there is
    /// one, a letter, and the name.
    fn find(symbols: &str) -> Result<Places> {
        let find = |wanted: &str| {
            let line = symbols.lines().find_map(|line| {
                let (place, name) = [" T ", " t "].iter().find_map(|kind| line.split_once(kind))?;
                (name.split(" (.llvm.").next() == Some(wanted)).then_some(place)
            });
            let mut numbers = line.unwrap_or("").split_whitespace();
            let mut next = || u64::from_str_radix(numbers.next()?, 16).ok();
            let start = next().ok_or_else(|| format!("the kernel has no symbol {wanted}"))?;
            Ok::<_, crate::DynError>(start..start + next().unwrap_or(0))
        };
        Ok(Places {
            start: find("start")?.start,
            idle: find("arch_idle")?,
            stop: find("aarch64::fatal::stop")?,
            switch: find("aarch64::swtch::swtch")?.start,
            interrupt: find("aarch64::gic::irq")?.start,
            entry: find("aarch64::trap::entry::trap_entry")?,
            scheduler: find("port::proc::sched::scheduler")?,
            panic: find("aarch64::runtime::oom")?.start,
            print: find("aarch64::stack::here::print_start")?.start,
        })
    }

    fn of(kernel: &Path) -> Result<Places> {
        let mut nm = Command::new(llvm_tool("NM", "llvm-nm"));
        let output = nm.args(["--demangle", "--print-size"]).arg(kernel).output()?;
        if !output.status.success() {
            return Err(format!("nm: {}", String::from_utf8_lossy(&output.stderr)).into());
        }
        Places::find(&String::from_utf8_lossy(&output.stdout))
    }

    fn is_idle(&self, state: State) -> bool {
        self.idle.contains(&state.pc) && state.pstate & MASKED != 0
    }

    fn is_stopped(&self, state: State) -> bool {
        self.stop.contains(&state.pc) && state.pstate & MASKED != 0
    }
}

fn is_in_user_mode(state: State) -> bool {
    state.pstate & MODE == 0
}

/// QEMU, which ends with this, and a directory for the socket of its stub.
struct Machine {
    qemu: Child,
    dir: PathBuf,
    console: Arc<Mutex<Vec<u8>>>,
}

impl Machine {
    /// Start the machine `number` of this check.
    fn start(number: usize, qemu: &str, args: &[String], kernel: &Path) -> Result<Machine> {
        let name = format!("r9-stop-check-{}-{number}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        fs::create_dir(&dir)?;
        let stub = format!("unix:{},server=on,wait=off", dir.join("gdb").display());
        let started = Command::new(qemu)
            .args(args)
            .args(["-display", "none", "-monitor", "none", "-gdb", &stub, "-kernel"])
            .arg(kernel)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn();
        let mut qemu = started.inspect_err(|_| _ = fs::remove_dir(&dir))?;
        let mut output = qemu.stdout.take().expect("it is piped");
        let console = Arc::new(Mutex::new(Vec::new()));
        let machine = Machine { qemu, dir, console: console.clone() };
        std::thread::spawn(move || {
            let mut piece = [0; 4096];
            while let Ok(len @ 1..) = output.read(&mut piece) {
                console.lock().expect("no panic").extend_from_slice(&piece[..len]);
            }
        });
        Ok(machine)
    }

    fn printed(&self) -> String {
        String::from_utf8_lossy(&self.console.lock().expect("no panic")).into_owned()
    }

    fn wait_for(&self, text: &str) -> Result<()> {
        let start = Instant::now();
        while !self.printed().contains(text) {
            if start.elapsed() > BOOT {
                return Err(format!("the kernel did not print {text:?}").into());
            }
            sleep(Duration::from_millis(100));
        }
        Ok(())
    }

    fn type_keys(&mut self, keys: &[u8]) -> Result<()> {
        let input = self.qemu.stdin.as_mut().expect("it is piped");
        input.write_all(keys)?;
        Ok(input.flush()?)
    }
}

impl Drop for Machine {
    fn drop(&mut self) {
        let _ = self.qemu.kill();
        let _ = self.qemu.wait();
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// How many machines run at once.
const AT_ONCE: usize = 2;

/// Boot the kernel, the ELF file `elf` as `image`, in `qemu` with `args`, and check that all
/// CPUs stop when one fails, and what is printed in each of [`CASES`].  Give a line for each.
pub fn check(qemu: &str, args: &[String], elf: &Path, image: &Path) -> Result<Vec<String>> {
    let places = Places::of(elf)?;
    let one = |number: usize| -> std::result::Result<String, String> {
        let run = || -> Result<String> {
            let mut machine = Machine::start(number, qemu, args, image)?;
            machine.wait_for(READY)?;
            let said = match number.checked_sub(1) {
                None => stops_all(&mut machine, &places),
                Some(case) => prints_stack(&mut machine, &places, &CASES[case]),
            };
            said.map_err(|err| {
                let printed = machine.printed();
                let from = printed.char_indices().rev().nth(4000).map_or(0, |(at, _)| at);
                format!("{err}\n---- console ----\n{}", &printed[from..]).into()
            })
        };
        run().map_err(|err| err.to_string())
    };
    let mut said = Vec::new();
    let numbers: Vec<usize> = (0..=CASES.len()).collect();
    for numbers in numbers.chunks(AT_ONCE) {
        let ends: Vec<_> = std::thread::scope(|scope| {
            let runs: Vec<_> =
                numbers.iter().map(|&number| scope.spawn(move || one(number))).collect();
            runs.into_iter().map(|run| run.join().expect("no panic")).collect()
        });
        for end in ends {
            said.push(end?);
        }
    }
    Ok(said)
}

fn stops_all(machine: &mut Machine, places: &Places) -> Result<String> {
    machine.type_keys(COMPUTE)?;
    fail_one(&mut Gdb::connect(&machine.dir.join("gdb"))?, places)
}

/// Have an idle CPU of `machine` fail as `case` says, and check what is printed.  A key wakes the
/// shell, as an idle machine may not switch to another process for long.
fn prints_stack(machine: &mut Machine, places: &Places, case: &Case) -> Result<String> {
    let mut gdb = Gdb::connect(&machine.dir.join("gdb"))?;
    let idle = |states: &[State]| states.iter().position(|&state| places.is_idle(state));
    let before = machine.printed().len();
    let states = run_until(&mut gdb, SETTLE, |states| idle(states).is_some())?;
    let cpu = idle(&states).expect("one is");
    machine.type_keys(case.keys)?;
    (case.fail)(&mut gdb, places, cpu, states[cpu])?;
    machine.type_keys(b"\n")?;
    let start = Instant::now();
    let mut keys = case.resets.then_some(RESET);
    loop {
        gdb.run(PAUSE)?;
        let printed = machine.printed();
        let missing = missing(&printed[before..], case.expected);
        if missing.is_none() {
            if let Some(keys) = keys.take() {
                machine.type_keys(keys)?;
            }
            let has_ended = match case.resets {
                true => RESET_SAID.iter().any(|said| printed[before..].contains(said)),
                false => places.is_stopped(gdb.states()?[cpu]),
            };
            if has_ended && case.is_all && !is_end(&printed[before..], case.expected) {
                return Err(format!("when {}: the stack goes on", case.name).into());
            }
            if has_ended {
                return Ok(format!("ok, a panic comes to its end when {}", case.name));
            }
        }
        if start.elapsed() > STOP {
            let end = if case.resets { RESET_SAID[0] } else { "a cpu that has stopped" };
            let missing = missing.unwrap_or(end);
            return Err(format!("when {}: missing: {missing}", case.name).into());
        }
    }
}

/// The first of `expected` that is in no line of `text` after that of the one before.
fn missing<'a>(text: &str, expected: &[&'a str]) -> Option<&'a str> {
    let mut lines = text.lines();
    expected.iter().copied().find(|expected| !lines.any(|line| line.contains(expected)))
}

/// Whether no line of a stack comes after the last of `expected`, which are all in `text`.
fn is_end(text: &str, expected: &[&str]) -> bool {
    let mut lines = text.lines();
    expected.iter().for_each(|expected| _ = lines.find(|line| line.contains(expected)));
    !lines.next().is_some_and(|line| line.starts_with("  "))
}

/// Do what the module says with the machine behind `gdb`, whose shell computes.  A CPU that is
/// given the shell once its timer is off keeps it, having no tick, so then another's is turned
/// off too.
fn fail_one(gdb: &mut Gdb, places: &Places) -> Result<String> {
    let other_idle = |quiet: usize, states: &[State]| {
        (0..states.len()).find(|&cpu| cpu != quiet && places.is_idle(states[cpu]))
    };
    let start = Instant::now();
    let (quiet, failing, states) = loop {
        let quiet = turn_timer_off(gdb, places)?;
        let has_process = |states: &[State]| is_in_user_mode(states[quiet]);
        let states = run_until(gdb, SETTLE, |states| {
            let is_ready = places.is_idle(states[quiet]) && other_idle(quiet, states).is_some();
            has_process(states) || is_ready && states.iter().copied().any(is_in_user_mode)
        })
        .map_err(|err| format!("no idle cpu beside {quiet} and one in user mode: {err}"))?;
        match other_idle(quiet, &states) {
            Some(failing) if !has_process(&states) => break (quiet, failing, states),
            _ if start.elapsed() > SETTLE => return Err("no quiet cpu stays idle".into()),
            _ => {}
        }
    };
    let user = states.iter().copied().position(is_in_user_mode).expect("one is");
    gdb.write(places.start, &FAIL.to_le_bytes())?;
    gdb.set_pc(failing, places.start)?;

    let who = format!("cpu {failing} to fail, {quiet} without ticks, {user} in user mode");
    let start = Instant::now();
    let mut looks = 0;
    loop {
        looks += 1;
        gdb.run(PAUSE)?;
        let states = gdb.states()?;
        let mut others = states.iter().enumerate().filter(|&(cpu, _)| cpu != failing);
        if others.all(|(_, &state)| places.is_stopped(state)) {
            return Ok(format!("ok, all stopped: {who}"));
        }
        if start.elapsed() > STOP {
            let looks = format!("{looks} looks in {:?}", start.elapsed());
            return Err(
                format!("not all stopped: {who}: {looks}: the cpus are at {states:x?}").into()
            );
        }
        // One that is idle has not failed, whatever it was told.
        if places.is_idle(states[failing]) {
            gdb.set_pc(failing, places.start)?;
        }
    }
}

/// Turn the timer of an idle CPU off, have it idle on, and give its number.  One that is told to
/// and is found elsewhere is told again, or another is.
fn turn_timer_off(gdb: &mut Gdb, places: &Places) -> Result<usize> {
    let code: Vec<u8> = QUIET.iter().flat_map(|code| code.to_le_bytes()).collect();
    gdb.write(places.start, &code)?;
    let start = Instant::now();
    while start.elapsed() < SETTLE {
        let idle = |states: &[State]| states.iter().position(|&state| places.is_idle(state));
        let states = run_until(gdb, SETTLE, |states| idle(states).is_some())?;
        let quiet = idle(&states).expect("one is");
        gdb.set_pc(quiet, places.start)?;
        let states_then = run_until(gdb, SETTLE, |states| states[quiet].pc != places.start)?;
        if states_then[quiet].pc == places.start + 4 {
            gdb.set_pc(quiet, states[quiet].pc)?;
            return Ok(quiet);
        }
    }
    Err("no cpu turned its timer off".into())
}

/// Have the machine go on, for `limit` at most, until its CPUs are as `is_right` says, and give
/// their states.
fn run_until(
    gdb: &mut Gdb,
    limit: Duration,
    is_right: impl Fn(&[State]) -> bool,
) -> Result<Vec<State>> {
    let start = Instant::now();
    loop {
        gdb.run(PAUSE)?;
        let states = gdb.states()?;
        if is_right(&states) {
            return Ok(states);
        }
        if start.elapsed() > limit {
            return Err(format!("the cpus are at {states:x?}").into());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SYMBOLS: &str = "\
ffff800000000000 T start
ffff800000096878 0000000000000008 T arch_idle
ffff8000000acbdc 00000000000000f0 t aarch64::fatal::die
ffff8000000acdcc 0000000000000040 t aarch64::fatal::stop (.llvm.10921556009089104624)
ffff8000000b0000 0000000000000040 t aarch64::swtch::swtch
ffff8000000b1000 0000000000000140 t aarch64::stack::here::print_start
ffff8000000b2000 0000000000000140 t aarch64::gic::irq
ffff8000000b3000 0000000000000024 t aarch64::runtime::oom
ffff8000000b4000 00000000000000e0 t aarch64::trap::entry::trap_entry
ffff8000000b5000 0000000000000200 T port::proc::sched::scheduler
ffff80000088d650 0000000000000018 d aarch64::fatal::FATAL (.llvm.10921556009089104624)
";

    fn places() -> Places {
        Places::find(SYMBOLS).unwrap()
    }

    #[test]
    fn the_places_are_found_by_name() {
        let expected = Places {
            switch: 0xffff_8000_000b_0000,
            interrupt: 0xffff_8000_000b_2000,
            entry: 0xffff_8000_000b_4000..0xffff_8000_000b_40e0,
            scheduler: 0xffff_8000_000b_5000..0xffff_8000_000b_5200,
            panic: 0xffff_8000_000b_3000,
            print: 0xffff_8000_000b_1000,
            start: 0xffff_8000_0000_0000,
            idle: 0xffff_8000_0009_6878..0xffff_8000_0009_6880,
            stop: 0xffff_8000_000a_cdcc..0xffff_8000_000a_ce0c,
        };
        assert_eq!(places(), expected);
        let err = Places::find(&SYMBOLS.replace("stop", "end")).unwrap_err();
        assert_eq!(err.to_string(), "the kernel has no symbol aarch64::fatal::stop");
    }

    #[test]
    fn what_is_missing_is_looked_for_in_order() {
        let text = "one\r\n  two+0x4\r\none\r\n";
        assert_eq!(missing(text, &["one", "  two", "one"]), None);
        assert_eq!(missing(text, &["  two", "two"]), Some("two"));
        assert_eq!(missing(text, &["one", "one", "  two"]), Some("  two"));
    }

    #[test]
    fn a_stack_that_goes_on_is_seen() {
        let expected = ["stack:", "    one"];
        assert!(is_end("stack:\r\n    one+0x4\r\n", &expected));
        assert!(is_end("stack:\n    one+0x4\nconsole: resetting\n    two\n", &expected));
        for next in ["    two", "  in an exception, which interrupted"] {
            assert!(!is_end(&format!("stack:\n    one+0x4\n{next}\n"), &expected));
        }
    }

    /// A CPU has stopped only in the one function and with interrupts masked.
    #[test]
    fn a_stopped_cpu_is_told_from_an_idle_one() {
        let at = |pc, pstate| State { pc, pstate, ..State::default() };
        let (idle, stop) = (0xffff_8000_0009_687c, 0xffff_8000_000a_cdf0);
        let places = places();
        assert!(places.is_idle(at(idle, 0x3c5)) && !places.is_stopped(at(idle, 0x3c5)));
        assert!(places.is_stopped(at(stop, 0x3c5)) && !places.is_idle(at(stop, 0x3c5)));
        assert!(!places.is_stopped(at(stop, 0x345)) && !places.is_idle(at(idle, 0x345)));
        assert!(is_in_user_mode(at(0x10000, 0x8000_0000)) && !is_in_user_mode(at(stop, 0x3c5)));
    }
}
