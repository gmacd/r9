//! What a CPU does that can't go on, after a panic or a trap that nothing handles: stop the
//! other CPUs, print why, stop the devices that would go on by themselves, print the stack, and
//! wait for the reset keys.
//!
//! The first CPU to come here prints.  Any other stops without a word, though it may hold
//! locks.  A CPU that comes here twice has failed while it did all this.  It prints why that
//! was, stops, and leaves the watchdog to reset the board, and a third time it only stops.
//!
//! # Stopping the others
//!
//! Each CPU looks whether another has come here when it takes an interrupt, before it takes a
//! lock, and the one that prints sends them all one.  A CPU that runs with interrupts masked
//! takes none until it unmasks them:
//! - One that holds a lock of the [`IrqLock`](port::mcslock::IrqLock) kind goes on until it has
//!   released it, so one that prints finishes its print first.
//! - One that waits for a lock of the CPU that panicked never stops, and does nothing.
//! - One in a long stretch goes on, and stops at the end of it.
//!
//! So the wait for them has a limit, [`WAIT_NS`].  One that runs on longer can't print, since the
//! console's lock is never released again, and nothing it does keeps the machine from being
//! reset.
//!
//! The way out takes no lock but the console's, for which [`port::devcons::seize`] also waits
//! that long at most, in case it was held by a CPU that has stopped, or by this one.

use core::arch::asm;
use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};

use port::arch::{cpu_id, splhi};
use port::mach::MAX_CPUS;
use port::println;

#[cfg(not(test))]
use crate::stack;
use crate::{devcons, gic, stack::Place, timer};

/// How long the CPU that prints waits for the others to stop, and then for the console: longer
/// than a line takes to print, or most of what is done with interrupts masked.
const WAIT_NS: u64 = 200_000_000;

/// The value of [`Fatal::owner`] while no CPU has come here.
const NOBODY: usize = usize::MAX;

/// What a CPU does, as far as one that panics must know.
const NOT_STARTED: u8 = 0;
const RUNNING: u8 = 1;
const STOPPED: u8 = 2;

/// What [`die`] is to do.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Claim {
    /// This CPU is the first here, and prints.
    First,
    /// It was the first, and has come here again.
    Again,
    /// It only stops.
    Stop,
}

/// Which CPU has come here first, and what each is doing.
///
/// A CPU that joins says so and then looks for an owner, and one that dies becomes the owner
/// and then looks who runs.  In the one order of these accesses one of the two sees the other.
struct Fatal {
    owner: AtomicUsize,
    is_again: AtomicBool,
    cpus: [AtomicU8; MAX_CPUS],
}

static FATAL: Fatal = Fatal::new();

impl Fatal {
    const fn new() -> Fatal {
        Fatal {
            owner: AtomicUsize::new(NOBODY),
            is_again: AtomicBool::new(false),
            cpus: [const { AtomicU8::new(NOT_STARTED) }; MAX_CPUS],
        }
    }

    fn claim(&self) -> Claim {
        let cpu = cpu_id();
        match self.owner.compare_exchange(NOBODY, cpu, Ordering::SeqCst, Ordering::SeqCst) {
            Ok(_) => Claim::First,
            Err(owner) if owner == cpu && !self.is_again.swap(true, Ordering::Relaxed) => {
                Claim::Again
            }
            Err(_) => Claim::Stop,
        }
    }

    fn is_claimed(&self) -> bool {
        self.owner.load(Ordering::SeqCst) != NOBODY
    }

    /// Say what this CPU does.
    fn set_state(&self, state: u8) {
        if let Some(cpu) = self.cpus.get(cpu_id()) {
            cpu.store(state, Ordering::SeqCst);
        }
    }

    /// Whether a CPU other than this one runs.
    fn others_run(&self) -> bool {
        let here = cpu_id();
        let mut cpus = self.cpus.iter().enumerate();
        cpus.any(|(cpu, state)| cpu != here && state.load(Ordering::SeqCst) == RUNNING)
    }
}

/// Have a CPU that panics stop this one and wait for it, from now on.  Each CPU calls this
/// once, when its interface of the GIC is set up and before it unmasks interrupts for the first
/// time.  If one has panicked already, this stops at once.
pub fn join() {
    FATAL.set_state(RUNNING);
    stop_after_panic();
}

/// Stop this CPU if another has panicked.  Interrupts must be masked.
pub fn stop_after_panic() {
    if FATAL.is_claimed() {
        stop();
    }
}

/// End the kernel, for the reason `message`, as the module says, and print the stack that leads to
/// `place`, or here if there is none.
pub fn die(message: fmt::Arguments<'_>, place: Option<Place>) -> ! {
    splhi();
    match FATAL.claim() {
        Claim::First => {
            if FATAL.others_run() {
                gic::interrupt_others();
                wait(&mut || !FATAL.others_run());
            }
            port::devcons::seize(wait);
            println!("{message}");
            stop_devices();
            print_stack(place);
            devcons::wait_for_reset()
        }
        Claim::Again => {
            port::devcons::seize(|_| ());
            println!("\npanic: fatal path re-entered\n{message}");
            stop()
        }
        Claim::Stop => stop(),
    }
}

/// Print the stack that leads to `place`, or here.
#[cfg(not(test))]
fn print_stack(place: Option<Place>) {
    place.map_or_else(stack::print_from_here, stack::print);
}

/// The host has no kernel stack.
#[cfg(test)]
fn print_stack(_place: Option<Place>) {}

/// Stop the devices that would go on using memory or making sound.  This takes no lock, and
/// allocates nothing.
fn stop_devices() {
    crate::usb::stop(crate::usb::End::Now);
    crate::hdmi::silence();
}

/// Wait until `done` gives true, for [`WAIT_NS`] at most, or not at all without a clock.
fn wait(done: &mut dyn FnMut() -> bool) {
    if timer::checked_frequency().is_ok() {
        timer::wait_for(WAIT_NS, done);
    }
}

/// Stop this CPU, with interrupts masked, and say so.  The interrupt that had it stop stays
/// pending, which would end a `wfi` at once, but not a `wfe` while it is masked.
fn stop() -> ! {
    FATAL.set_state(STOPPED);
    loop {
        // SAFETY: waits for an event with no side effects beyond waiting.
        unsafe { asm!("wfe", options(nomem, preserves_flags)) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trap::set_test_cpu_id;

    fn claim_on(fatal: &Fatal, cpu: usize) -> Claim {
        set_test_cpu_id(cpu);
        fatal.claim()
    }

    /// The first CPU prints, though it is not CPU 0, and once more the second time.  The
    /// others stop, whenever they come.
    #[test]
    fn the_first_cpu_prints_and_the_others_stop() {
        let fatal = Fatal::new();
        assert!(!fatal.is_claimed());
        assert_eq!(claim_on(&fatal, 2), Claim::First);
        assert!(fatal.is_claimed());
        assert_eq!(claim_on(&fatal, 0), Claim::Stop);
        assert_eq!(claim_on(&fatal, 2), Claim::Again);
        assert_eq!(claim_on(&fatal, 0), Claim::Stop);
        assert_eq!(claim_on(&fatal, 2), Claim::Stop);
    }

    /// Of CPUs that panic at once, one prints.
    #[test]
    fn one_of_many_prints() {
        for _ in 0..100 {
            let fatal = Fatal::new();
            let start = std::sync::Barrier::new(MAX_CPUS);
            let claims = std::thread::scope(|scope| {
                let claim = |cpu| {
                    start.wait();
                    claim_on(&fatal, cpu)
                };
                let cpus: [_; MAX_CPUS] =
                    core::array::from_fn(|cpu| scope.spawn(move || claim(cpu)));
                cpus.map(|cpu| cpu.join().unwrap())
            });
            assert_eq!(claims.iter().filter(|&&claim| claim == Claim::First).count(), 1);
            assert_eq!(claims.iter().filter(|&&claim| claim == Claim::Stop).count(), 3);
        }
    }

    /// Only the others are waited for, those that have started, until they have stopped.
    #[test]
    fn a_cpu_waits_for_the_others_that_run() {
        let fatal = Fatal::new();
        let set = |cpu, state| {
            set_test_cpu_id(cpu);
            fatal.set_state(state);
            set_test_cpu_id(1);
        };
        set(1, RUNNING);
        assert!(!fatal.others_run());
        for cpu in [0, MAX_CPUS - 1] {
            set(cpu, RUNNING);
            assert!(fatal.others_run());
            set(cpu, STOPPED);
            assert!(!fatal.others_run());
        }
    }
}
