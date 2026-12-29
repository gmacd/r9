//! The check that a panic stops every CPU, whatever it does: `cargo xtask stop-check`.
//!
//! The message of a panic comes out whole even when others run on, so this looks at the CPUs
//! themselves, through QEMU's gdb stub.  It boots the kernel and has the shell compute without
//! end.  Then one CPU runs a user process and others idle, of which one has its timer
//! turned off, so that it takes no tick any more, and one is made to fail.  Within
//! [`STOP`] each of the others must be where a CPU stops for good.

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
    fn start(qemu: &str, args: &[String], kernel: &Path) -> Result<Machine> {
        let dir = std::env::temp_dir().join(format!("r9-stop-check-{}", std::process::id()));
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

/// Boot the kernel, the ELF file `elf` as `image`, in `qemu` with `args`, and check that all
/// CPUs stop when one fails.  Give a line that says so.
pub fn check(qemu: &str, args: &[String], elf: &Path, image: &Path) -> Result<String> {
    let places = Places::of(elf)?;
    let mut machine = Machine::start(qemu, args, image)?;
    machine.wait_for(READY)?;
    machine.type_keys(COMPUTE)?;
    let mut gdb = Gdb::connect(&machine.dir.join("gdb"))?;
    fail_one(&mut gdb, &places).map_err(|err| {
        let printed = machine.printed();
        let from = printed.char_indices().rev().nth(2000).map_or(0, |(at, _)| at);
        format!("{err}\n---- console ----\n{}", &printed[from..]).into()
    })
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
    loop {
        gdb.run(PAUSE)?;
        let states = gdb.states()?;
        let mut others = states.iter().enumerate().filter(|&(cpu, _)| cpu != failing);
        if others.all(|(_, &state)| places.is_stopped(state)) {
            return Ok(format!("ok, all stopped: {who}"));
        }
        if start.elapsed() > STOP {
            return Err(format!("not all stopped: {who}: the cpus are at {states:x?}").into());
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
ffff80000088d650 0000000000000018 d aarch64::fatal::FATAL (.llvm.10921556009089104624)
";

    fn places() -> Places {
        Places::find(SYMBOLS).unwrap()
    }

    #[test]
    fn the_places_are_found_by_name() {
        let expected = Places {
            start: 0xffff_8000_0000_0000,
            idle: 0xffff_8000_0009_6878..0xffff_8000_0009_6880,
            stop: 0xffff_8000_000a_cdcc..0xffff_8000_000a_ce0c,
        };
        assert_eq!(places(), expected);
        let err = Places::find(&SYMBOLS.replace("stop", "end")).unwrap_err();
        assert_eq!(err.to_string(), "the kernel has no symbol aarch64::fatal::stop");
    }

    /// A CPU has stopped only in the one function and with interrupts masked.
    #[test]
    fn a_stopped_cpu_is_told_from_an_idle_one() {
        let at = |pc, pstate| State { pc, pstate };
        let (idle, stop) = (0xffff_8000_0009_687c, 0xffff_8000_000a_cdf0);
        let places = places();
        assert!(places.is_idle(at(idle, 0x3c5)) && !places.is_stopped(at(idle, 0x3c5)));
        assert!(places.is_stopped(at(stop, 0x3c5)) && !places.is_idle(at(stop, 0x3c5)));
        assert!(!places.is_stopped(at(stop, 0x345)) && !places.is_idle(at(idle, 0x345)));
        assert!(is_in_user_mode(at(0x10000, 0x8000_0000)) && !is_in_user_mode(at(stop, 0x3c5)));
    }
}
