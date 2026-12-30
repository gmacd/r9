//! How long each process has run, by the machine's counter.
//!
//! A CPU counts for the process that it runs, from the pick until the switch away, in a
//! [`Clock`] of its own: at each entry from user mode what has passed is time of the program,
//! and at each return to it, time of the kernel for the program.  An interrupt counts for the
//! process that it comes in, as does a wait for a lock.  The scheduler and an idle CPU count for
//! nobody.
//!
//! The process gets what was counted when it switches away, in the hold of the table lock that
//! [`sched`] has anyway, so the entries and returns take no lock and touch nothing that
//! another CPU does.  What is read of a process that runs on another CPU is therefore behind by
//! what it has run since its pick, which is about a slice at most.  For the caller
//! itself it is exact.
//!
//! All is kept in steps of the counter, and turned into milliseconds only where it is shown.

use super::*;
use crate::arch::{counter, counter_to_ns};
use core::sync::atomic::AtomicU64;

/// What a CPU has counted for the process it runs, since the last switch.  Only that CPU uses it,
/// with interrupts masked.
pub(crate) struct Clock {
    since: AtomicU64,
    user: AtomicU64,
    system: AtomicU64,
}

impl Clock {
    pub(crate) const fn new() -> Clock {
        Clock { since: AtomicU64::new(0), user: AtomicU64::new(0), system: AtomicU64::new(0) }
    }

    /// Begin to count for a process that is picked, in the kernel.
    pub(super) fn start(&self) {
        self.since.store(counter(), Ordering::Relaxed);
    }

    /// Add what has passed since the last call to `part`.  The CPU may read the counter ahead of
    /// its turn, so it can be a little less than the last time.  Then nothing has passed, and the
    /// next count is from that last time.
    fn count(&self, part: &AtomicU64) {
        let since = self.since.load(Ordering::Relaxed);
        let now = counter().max(since);
        let passed = now - since;
        part.store(part.load(Ordering::Relaxed) + passed, Ordering::Relaxed);
        self.since.store(now, Ordering::Relaxed);
    }

    /// Give `times`, those of the process that runs here in the kernel, all that was counted.
    pub(super) fn settle(&self, times: &mut Times) {
        self.count(&self.system);
        times.own.user += self.user.load(Ordering::Relaxed);
        times.own.system += self.system.load(Ordering::Relaxed);
        self.user.store(0, Ordering::Relaxed);
        self.system.store(0, Ordering::Relaxed);
    }

    #[cfg(test)]
    pub(crate) fn reset(&self) {
        for part in [&self.since, &self.user, &self.system] {
            part.store(0, Ordering::Relaxed);
        }
    }
}

/// Count what has passed as time of the program, on an entry to the kernel from user mode.  The
/// machine calls this first, with interrupts masked.
pub fn enter_kernel() {
    let clock = &mach().clock;
    clock.count(&clock.user);
}

/// Count what has passed as time of the kernel, on the way to user mode, with interrupts masked.
/// [`note::before_user`] does this, and what has more to do after that calls it again.
pub(super) fn leave_kernel() {
    let clock = &mach().clock;
    clock.count(&clock.system);
}

/// Time in user mode, in the kernel, and from start to end, in steps of the counter.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Spent {
    pub user: u64,
    pub system: u64,
    pub real: u64,
}

impl Spent {
    pub(super) const NONE: Spent = Spent { user: 0, system: 0, real: 0 };

    /// The three times in whole milliseconds.
    pub fn in_ms(&self) -> [u64; 3] {
        [self.user, self.system, self.real].map(|time| counter_to_ns(time) / 1_000_000)
    }

    fn add(&mut self, other: Spent) {
        self.user += other.user;
        self.system += other.system;
        self.real += other.real;
    }
}

/// The times of a process, and of the children it has waited for.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Times {
    pub own: Spent,
    pub children: Spent,
}

impl Times {
    /// What the parent is told of a process that has ended: its processor time with that of its
    /// children, and its own real time.
    pub(super) fn total(&self) -> Spent {
        Spent {
            user: self.own.user + self.children.user,
            system: self.own.system + self.children.system,
            real: self.own.real,
        }
    }

    /// Add what a child that has ended is told to have [spent](Times::total).
    pub(super) fn add_child(&mut self, spent: Spent) {
        self.children.add(spent);
    }
}

impl Proc {
    /// Begin the times of a new process.
    pub(super) fn start_times(&mut self) {
        self.times = Times::default();
        self.made_at = counter();
    }

    /// How long ago the process was made.
    pub(super) fn age(&self) -> u64 {
        counter().saturating_sub(self.made_at)
    }
}
