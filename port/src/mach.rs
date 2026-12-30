//! Per-CPU state: one [`Mach`] per CPU, in a static array reached through
//! [`mach`].

use core::cell::SyncUnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

use crate::arch::{ArchContext, cpu_id};
use crate::proc::Clock;

/// The greatest number of CPUs the kernel tracks.
pub const MAX_CPUS: usize = 4;

/// The value of [`Mach::current`] when no process runs on this CPU.
pub const NO_PROCESS: usize = 0;

/// One CPU's state.  The CPU number is fixed when the array is built, so it
/// is a plain field.  The fields that change later are an atomic and the
/// scheduler's context cell: the atomic is sound without `unsafe` and
/// correct whether or not interrupts are masked around an access, and the
/// cell is touched by this CPU's scheduler and by the process-side switch
/// that lands on it, with interrupts masked across every context switch
/// that stores into or loads from it, so no other CPU or interrupt handler
/// can see a half-written context.
///
/// Each has its cache lines for itself, since its CPU writes to it at each system call.
#[repr(align(64))]
pub struct Mach {
    /// This CPU's number, in `0..MAX_CPUS`.
    pub cpu: usize,

    /// The scheduler's saved context: where the scheduler loop of this CPU
    /// resumes when a process switches back to it.
    pub sched_ctx: SyncUnsafeCell<ArchContext>,

    /// The process running on this CPU, a pid, or [`NO_PROCESS`].  The
    /// scheduler sets it before switching to a process, and a process
    /// clears it when it switches to the scheduler;
    /// [`crate::proc::up`] reads it.
    pub current: AtomicUsize,

    /// Set by the timer tick when the running process has used up its time
    /// slice, and by a wake, on any CPU, when that one had used up a slice before, and
    /// read by [`crate::proc::preempt_check`] on the IRQ return path, which
    /// switches to the scheduler when the mark stands.  The scheduler clears it
    /// when it picks the next process: a mark left from when no process ran on this
    /// CPU names no process's slice, and a newly picked process should run its own
    /// slice before the next tick marks one due.
    ///
    /// Only this CPU clears it, and it does so under the process table lock.  Another sets it in
    /// a hold in which it sees which process runs here, so the mark is for that one.  Then it
    /// interrupts this CPU ([`crate::arch::interrupt_cpu`]), whose handler returns
    /// through the check, which thus finds the mark.
    pub preempt_due: AtomicBool,

    /// The timer ticks this CPU's running process has run since the last
    /// reschedule mark was cleared.  The timer tick raises it by one and
    /// marks [`preempt_due`] once the count reaches
    /// [`crate::proc::SLICE_TICKS`]; the scheduler clears the mark and this
    /// counter together when it picks the next process, so a process runs a
    /// slice of `SLICE_TICKS` ticks before the next tick marks a reschedule
    /// due.  Only this CPU's tick raises it and only this CPU's scheduler
    /// clears it, so it is per-CPU state and an atomic is enough.
    pub slice_ticks: AtomicU64,

    /// When this CPU's scheduler picked the running process, on the machine's monotonic
    /// clock: how long that one has run is counted from here.
    pub picked_at: AtomicU64,

    /// What the running process has run since then.
    pub(crate) clock: Clock,

    /// Whether the program that runs here stops at its next system call.  Each way to user mode
    /// sets it, and only this CPU uses it, with interrupts masked.
    pub traces: AtomicBool,

    /// How often this CPU's scheduler has picked a process with an address space, for a
    /// self-test.
    pub user_picks: AtomicU64,
}

impl Mach {
    const fn new(cpu: usize) -> Mach {
        Mach {
            cpu,
            sched_ctx: SyncUnsafeCell::new(ArchContext::empty()),
            current: AtomicUsize::new(NO_PROCESS),
            preempt_due: AtomicBool::new(false),
            slice_ticks: AtomicU64::new(0),
            picked_at: AtomicU64::new(0),
            clock: Clock::new(),
            traces: AtomicBool::new(false),
            user_picks: AtomicU64::new(0),
        }
    }
}

/// One [`Mach`] per CPU, each holding its own number.
static MACHES: [Mach; MAX_CPUS] = [Mach::new(0), Mach::new(1), Mach::new(2), Mach::new(3)];

/// This CPU's [`Mach`], found through the machine interface's CPU number.  A process calls
/// this, and uses what it gets, only with interrupts masked, since it may go on at another
/// CPU after an interrupt.
pub fn mach() -> &'static Mach {
    &MACHES[cpu_id()]
}

/// How often each CPU has picked a process with an address space.
pub fn user_picks() -> [u64; MAX_CPUS] {
    MACHES.each_ref().map(|mach| mach.user_picks.load(Ordering::Relaxed))
}

/// The [`Mach`] of the CPU `cpu`, for what one CPU does to another.
pub(crate) fn mach_of(cpu: usize) -> &'static Mach {
    &MACHES[cpu]
}

/// The address of the first [`Mach`].  aarch64 keeps a pointer to this CPU's
/// [`Mach`] in TPIDR_EL1 and finds the CPU's number from the offset of that
/// pointer into the array.
pub fn base() -> usize {
    core::ptr::addr_of!(MACHES) as usize
}

/// Put every [`Mach`] back to its boot state.
#[cfg(test)]
pub(crate) fn reset_for_test() {
    use core::sync::atomic::Ordering::Relaxed;
    for mach in &MACHES {
        mach.current.store(NO_PROCESS, Relaxed);
        mach.preempt_due.store(false, Relaxed);
        mach.slice_ticks.store(0, Relaxed);
        mach.picked_at.store(0, Relaxed);
        mach.clock.reset();
        mach.traces.store(false, Ordering::Relaxed);
        mach.user_picks.store(0, Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::set_test_cpu_id;

    /// `mach` returns the [`Mach`] of the CPU number the machine interface
    /// reports, and the same one each time.
    #[test]
    fn mach_is_the_cpus_own() {
        set_test_cpu_id(0);
        let first = mach();
        assert_eq!(first.cpu, 0);
        assert!(core::ptr::eq(first, mach()));

        set_test_cpu_id(MAX_CPUS - 1);
        let last = mach();
        assert_eq!(last.cpu, MAX_CPUS - 1);
        assert!(core::ptr::eq(last, mach()));
        assert!(!core::ptr::eq(first, last));
    }

    /// The array holds `MAX_CPUS` [`Mach`]s, each with its own number.
    #[test]
    fn array_holds_one_mach_per_cpu() {
        assert_eq!(MACHES.len(), MAX_CPUS);
        for (idx, mach) in MACHES.iter().enumerate() {
            assert_eq!(mach.cpu, idx);
        }
        assert_eq!(base(), core::ptr::addr_of!(MACHES[0]) as usize);
    }

    /// A CPU number outside the array panics rather than reading another
    /// CPU's state.
    #[test]
    #[should_panic]
    fn cpu_number_beyond_the_array_panics() {
        set_test_cpu_id(MAX_CPUS);
        let _ = mach();
    }
}
