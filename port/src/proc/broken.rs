//! Processes that a fault ended, kept for a debugger.
//!
//! A process that faults closes its files, tells its parent, and leaves its program for good.  It
//! is [`Broken`](State::Broken) then: its memory, its text and its registers stay as they were at
//! the fault.  What it shares with others doesn't stay: files, that of its program too, and
//! attached memory, which may be a device's.  So nobody waits for something that only a debugger
//! would give back, and to free what it has needs nobody else, wherever memory runs short.
//!
//! Its parent collects it as any child that has ended, and the slot stays behind without a parent.
//! One that nobody has collected when it is freed becomes a [`Zombie`](State::Zombie).
//!
//! It never runs again.  Whoever ends it frees what it has: a [`kill`](super::kill), the fault of
//! another when there are more than the [limit](set_broken_limit), which ends the oldest, or a
//! process that finds no memory or no slot, which ends all of them.

use super::sched::{Ending, take_remains};
use super::*;
use crate::arch::{IntrStatus, Owned, aspace_switch};
use crate::dev::{ERR_BADARG, ERR_NOMEM};

/// How many are kept when nobody has said otherwise.
pub const BROKEN_DEFAULT: usize = 4;

/// The highest limit.
pub const BROKEN_MAX: usize = 8;

/// The most memory of one that is kept, in bytes.
const MOST_MEMORY: usize = 64 << 20;

/// Whether the running process is kept when it ends by a fault now.
pub(super) fn is_kept(table: &Table, idx: usize) -> bool {
    let proc = &table.procs[idx];
    let size: usize = proc.segments.iter().map(|segment| segment.top - segment.base).sum();
    table.broken_limit > 0 && !proc.dying && size <= MOST_MEMORY
}

/// Make the running process `pid`, which has closed its files, [`Broken`](State::Broken) with
/// `reason`, and return true, or do nothing when it is not [kept](is_kept).
pub(super) fn keep(table: &mut Table, pid: Pid, reason: DeathReason) -> bool {
    let idx = table.slot_of(pid).expect("keep: process has no slot");
    if !is_kept(table, idx) {
        return false;
    }
    exit::free_children(table, pid);
    let proc = &mut table.procs[idx];
    proc.reason = reason;
    proc.has_registers = true;
    proc.stops.take_back();
    proc.broken_number = table.next_broken;
    proc.state = State::Broken;
    table.next_broken += 1;
    true
}

/// End the [`Broken`](State::Broken) process in the slot `idx`, and return what the caller has to
/// give back.  That is nothing while a CPU is still on its stack, whose scheduler does it then.
pub(super) fn end(table: &mut Table, idx: usize) -> Option<Ending> {
    debug_assert!(table.procs[idx].state == State::Broken);
    stop::tell(table, idx, Err(ERR_GONE));
    let proc = &mut table.procs[idx];
    proc.state = State::Dead;
    proc.cpu.is_none().then(|| take_remains(proc))
}

/// Give back what `ending` leaves, for the running process, whose own space is loaded again after
/// that.
pub(super) fn free(ending: Ending) {
    ending.finish();
    if let Some(own) = current_aspace() {
        aspace_switch(own);
    }
}

/// End the oldest while there are more than `limit`, up to the first that the caller has to give
/// back.
pub(super) fn end_excess(table: &mut Table, limit: usize) -> Option<Ending> {
    loop {
        let broken = || (0..NPROC).filter(|&idx| table.procs[idx].state == State::Broken);
        if broken().count() <= limit {
            return None;
        }
        let oldest = broken().min_by_key(|&idx| table.procs[idx].broken_number)?;
        if let Some(ending) = end(table, oldest) {
            return Some(ending);
        }
    }
}

/// The number that are kept at most.
pub fn broken_limit() -> usize {
    with_table(|table| table.broken_limit)
}

/// Keep `limit` at most from now on, which is [`BROKEN_MAX`] or less, and end the oldest of those
/// that are too many.
pub fn set_broken_limit(limit: usize) -> crate::Result<()> {
    if limit > BROKEN_MAX {
        return Err(ERR_BADARG);
    }
    with_table(|table| table.broken_limit = limit);
    while let Some(ending) = with_table(|table| end_excess(table, table.broken_limit)) {
        free(ending);
    }
    Ok(())
}

/// End all that are kept, for a caller that is short of memory or of a slot, and wait for those
/// that others are ending.  The caller holds no lock but a [`QLock`](crate::qlock::QLock).
fn end_all_broken() {
    while let Some(ending) = with_table(|table| end_excess(table, 0)) {
        free(ending);
    }
    let is_ending = |proc: &Proc| proc.state == State::Dead && proc.broken_number != 0;
    while with_table(|table| table.procs.iter().any(is_ending)) {
        yield_now();
    }
}

/// The errors that say that there is no memory or no slot.
const SHORTAGES: [&str; 7] = [
    ERR_NOMEM,
    exec::ERR_NOPAGES,
    exec::ERR_NOSPACE,
    fork::ERR_NOCOPY,
    fork::ERR_NOSTATE,
    fork::ERR_NOPROCS,
    fork::ERR_NOSTACKS,
];

/// Do `f`, and once more when it was short of memory or of a slot and any process that was kept
/// has been freed since it began, by this one, which [ends all](end_all_broken), or by another.
pub fn with_room<T>(mut f: impl FnMut() -> crate::Result<T>) -> crate::Result<T> {
    let freed = || with_table(|table| table.freed_broken);
    let before = freed();
    let done = f();
    if !done.as_ref().is_err_and(|err| SHORTAGES.contains(err)) {
        return done;
    }
    end_all_broken();
    if freed() != before { f() } else { done }
}

/// [`arch::own_page`](crate::arch::own_page) for the running process, which ends those that are
/// kept when there is no memory, and tries again.  Interrupts are enabled for that, and then as
/// they were.
pub fn own_page(addr: usize) -> Owned {
    let owned = crate::arch::own_page(addr);
    if !matches!(owned, Owned::NoMemory) {
        return owned;
    }
    let status = crate::arch::splhi();
    crate::arch::splx(IntrStatus::Enabled);
    end_all_broken();
    crate::arch::splhi();
    crate::arch::splx(status);
    crate::arch::own_page(addr)
}
