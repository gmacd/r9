//! Stops for a debugger: a process is kept out of its program until it is started again.
//!
//! A process stops itself, in [`note::before_user`], the one place that every way to user mode
//! goes through.  So it is in no call and holds no lock, and the registers of its program are at
//! the top of its kernel stack.  It stops there for one of these reasons, in this order, and a
//! kill goes before them all:
//!
//! - It came to a breakpoint, and somebody waits for a stop or has asked for one that has not come,
//!   which this one uses up.  Without either a breakpoint is a fault.
//! - It was to go on for one instruction, which is done.  That is so too when a call or an exec has
//!   returned, or a note's handler is entered, and the next instruction is another program's or the
//!   handler's.
//! - It was [traced](super::calls) to the end of its call, which is done.
//! - [`stop`] asked for it.  The stop uses that up.
//! - It [hangs](set_hang) after an exec, and the program it is about to enter is new.
//! - A note is due and somebody waits for a stop, but not for that at a system call, unless it is
//!   held with all others that share its memory.  The note is delivered once the
//!   process is started, and only the next one stops it again.
//!
//! A stop does not end a sleep, so that a debugger changes nothing that it looks at.  The process
//! stops when its call is done.  But one that is asleep when a stop was asked for is as *still* as
//! one that has stopped, since it runs no instruction of its program before it stops, so a wait
//! for a stop is over then too.  A process is still only once no CPU has it.  One that is kept
//! [after a fault](super::broken) is still for good, and is not to be started.
//!
//! One process at a time waits for another, whose slot has its pid.  What becomes of the wait is
//! put into the slot of the one that waits, in the hold of the table lock in which it happens: the
//! process is still, it has ended, or somebody has started it.  So the wait does not depend on what
//! the process does after that.  A wait that is interrupted leaves what was asked for as it is, and
//! the process that it had started is to stop, so that it does not come to a breakpoint which
//! nobody waits for.  When it had started all, all are to stop, and so is one that joins them then.
//!
//! Processes that share their memory have one text, so a breakpoint is there for all of them, and
//! one that nobody waits for ends them all.  So they can be [stopped](stop_all) and
//! [started](start_all_and_wait) together.  Each of them then has the pid of the one that waits, and
//! one that joins them gets it too.  One that joins while any of them is held by such a stop, as
//! when only one of them does a step, is to stop as well: at the latest right after its first way to
//! user mode, where an interrupt awaits it.  Whenever a CPU lets go of one,
//! and when one ends or leaves for another program, the rest are looked at: if one has stopped the
//! others are asked to, and when all are still the wait is over.  One that leaves is nobody's
//! concern any more.  None can keep the wait up for ever: one that is asleep is still, whether or
//! not its sleep can be interrupted, and any other comes to its way to user mode, to a sleep or to
//! its end.

use super::calls::Call;
use super::note::Note;
use super::*;
use crate::arch::interrupt_cpu;
use crate::dev::{ERR_INTERRUPTED, ERR_PERM};

/// The error string for a message that only a stopped process takes, and for a wait that ends as
/// somebody else starts the process.
pub const ERR_NOT_STOPPED: &str = "process not stopped";

/// The error string for a second wait for the same process.
pub const ERR_IN_USE: &str = "in use";

/// Why a process is stopped.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Why {
    Breakpoint,
    Step,
    /// It is at the entry of a system call, which is not begun.
    Entry,
    /// Its system call is done.
    Done,
    Asked,
    Exec,
    Note,
}

/// Where a process that is traced stops next.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(super) enum Trace {
    No,
    /// At the entry of its next system call.
    ToEntry,
    /// At the end of the call that it is in.
    ToEnd,
}

/// What is wanted of a process by those that debug it, and what it waits for as one of them.
#[derive(Clone, Copy)]
pub(super) struct Stops {
    /// Whether it is to stop at its next way to user mode.
    pub(super) is_asked: bool,
    /// Whether it is to stop for a breakpoint that it has come to or for its step, which is done.
    trapped: Option<Why>,
    /// Whether it goes on for one instruction only, until it stops for whatever reason.
    pub(super) steps: bool,
    /// Whether it stops after each exec.
    hangs: bool,
    /// Whether it stops at a system call, until it stops for whatever reason.
    pub(super) trace: Trace,
    /// The system call that it was stopped at, until its program goes on.
    pub(super) call: Option<Call>,
    /// Why it stopped last.
    pub(super) why: Why,
    /// Whether the note that it stopped for is to be delivered without another stop.
    pub(super) passes_note: bool,
    /// The process that waits for this one to be still, or 0.
    pub(super) waiter: Pid,
    /// Whether that waits for all that share the memory.
    is_for_all: bool,
    /// Whether this one was asked to stop with all others, and has not been started since.
    pub(super) is_held: bool,
    /// What became of the wait of this process for another, which takes it as it returns.
    told: Option<crate::Result<()>>,
}

impl Stops {
    /// Whether the process is to stop and has not yet.
    fn is_pending(&self) -> bool {
        self.is_asked || self.steps || self.trace != Trace::No
    }

    /// Forget that the process is to stop.
    pub(super) fn take_back(&mut self) {
        (self.is_asked, self.steps, self.trace) = (false, false, Trace::No);
    }

    /// Be to stop, as one is that was asked.
    #[cfg(test)]
    pub(super) fn ask_for_test(&mut self) {
        self.is_asked = true;
    }

    /// Have been waited for with all others, or not.
    #[cfg(test)]
    pub(super) fn wait_for_test(&mut self, is_for_all: bool) {
        self.is_for_all = is_for_all;
    }

    pub(super) const NONE: Stops = Stops {
        is_asked: false,
        trapped: None,
        steps: false,
        hangs: false,
        trace: Trace::No,
        call: None,
        why: Why::Asked,
        passes_note: false,
        waiter: 0,
        is_for_all: false,
        is_held: false,
        told: None,
    };

    /// Those of a child of a fork.  One that is held with all others is traced for itself alone.
    pub(super) fn inherited(&self) -> Stops {
        let is_traced = self.trace != Trace::No && !self.is_held;
        let trace = if is_traced { Trace::ToEntry } else { Trace::No };
        Stops { hangs: self.hangs, trace, ..Stops::NONE }
    }

    /// Those of a process that this one starts in its memory, where some are held or none.
    pub(super) fn joined(&self, is_held: bool) -> Stops {
        let is_for_all = self.is_for_all && self.waiter != 0;
        Stops {
            is_asked: is_held,
            waiter: if is_for_all { self.waiter } else { 0 },
            is_for_all,
            is_held,
            ..self.inherited()
        }
    }
}

/// Why a process is stopped or will be, as a debugger is told.
#[derive(Clone, Copy)]
pub enum Reason {
    /// It was asked to stop and has not yet.
    Pending,
    Breakpoint,
    Step,
    /// It is at the entry of a system call.
    Call,
    /// Its system call is done.
    CallDone,
    Asked,
    Exec,
    Note(Note),
    /// A fault ended it, and it is kept.
    Broken(DeathReason),
}

/// Whether the running process `proc`, on its way to user mode with a frame, stops now.  If so it
/// is marked as stopped, and the caller switches away.
pub(super) fn is_to_stop(proc: &mut Proc) -> bool {
    let is_note_due = proc.notes.as_ref().is_some_and(|notes| notes.is_due());
    let stops = &mut proc.stops;
    let is_asked = core::mem::take(&mut stops.is_asked);
    stops.why = if let Some(why) = stops.trapped.take() {
        why
    } else if stops.trace == Trace::ToEnd {
        Why::Done
    } else if is_asked {
        Why::Asked
    } else if stops.hangs && !proc.has_registers {
        Why::Exec
    } else if is_note_due
        && stops.waiter != 0
        && !stops.passes_note
        && (stops.trace == Trace::No || stops.is_held)
    {
        Why::Note
    } else {
        return false;
    };
    (stops.steps, stops.trace) = (false, Trace::No);
    proc.has_registers = true;
    proc.state = State::Stopped;
    true
}

/// Whether the running process `proc`, which begins `call`, stops before that.  If so it is marked
/// as stopped, and the caller switches away.  A stop that was asked for is used up by this one.
pub(super) fn is_to_stop_at(proc: &mut Proc, call: Call) -> bool {
    if proc.stops.trace != Trace::ToEntry || proc.is_dying() {
        return false;
    }
    proc.stops.take_back();
    (proc.stops.why, proc.stops.call) = (Why::Entry, Some(call));
    proc.state = State::Stopped;
    true
}

/// Have the running process, which has come to a breakpoint, stop on its way back to user mode, and
/// return whether it will: only when somebody waits for that or has asked for a stop.  The
/// program goes on at the breakpoint itself.
pub fn stop_at_breakpoint() -> bool {
    note::with_me(|proc| {
        let stops = &mut proc.stops;
        let is_to_stop = stops.waiter != 0 || stops.is_asked;
        stops.trapped = is_to_stop.then_some(Why::Breakpoint);
        is_to_stop
    })
}

/// Have the running process, which has done the one instruction that it was to go on for, stop on
/// its way back to user mode, unless that was taken back meanwhile.
pub fn stop_after_step() {
    note::with_me(|proc| {
        if proc.stops.steps {
            proc.stops.trapped = Some(Why::Step);
        }
    });
}

/// Whether `proc` runs no instruction of its program until it is started, and no CPU has it.
fn is_still(proc: &Proc) -> bool {
    let is_out = match proc.state {
        State::Stopped | State::Broken => true,
        State::Sleeping => proc.stops.is_asked,
        _ => false,
    };
    is_out && proc.cpu.is_none()
}

/// End the wait for the process in the slot `idx`, if there is one, with `result`.
pub(super) fn tell(table: &mut Table, idx: usize, result: crate::Result<()>) {
    let waiter = table.procs[idx].stops.waiter;
    if waiter == 0 {
        return;
    }
    end_wait(table, waiter, false);
    if let Some(waiting) = table.slot_of(waiter) {
        table.procs[waiting].stops.told = Some(result);
        crate::sleep::wake_process(table, waiter);
    }
}

/// Have the process `waiter` wait for none any more, and ask those it waited for to stop if `asks`.
fn end_wait(table: &mut Table, waiter: Pid, asks: bool) {
    for proc in table.procs.iter_mut().filter(|proc| proc.stops.waiter == waiter) {
        proc.stops.waiter = 0;
        if asks {
            proc.stops.is_held |= proc.stops.is_for_all;
            ask(proc);
        }
    }
}

/// Whether the live process in the slot `other` has the memory of the one in the slot `idx`, or is
/// that.  One that is ending has it no more.
fn shares(table: &Table, other: usize, idx: usize) -> bool {
    let has = |membership| table.is_member_beside(other, idx, membership);
    table.procs[other].is_live() && (other == idx || has(Membership::Full) || has(Membership::Kept))
}

/// Do `f` with each process that has the memory of the one in the slot `idx`, that one too, until it
/// fails.
fn for_all(
    table: &mut Table,
    idx: usize,
    mut f: impl FnMut(&mut Table, usize) -> crate::Result<()>,
) -> crate::Result<()> {
    (0..NPROC).try_for_each(|i| if shares(table, i, idx) { f(table, i) } else { Ok(()) })
}

/// Whether `is` holds for any process that has the memory of the one in the slot `idx`.
fn any(table: &Table, idx: usize, is: impl Fn(&Proc) -> bool) -> bool {
    (0..NPROC).any(|i| shares(table, i, idx) && is(&table.procs[i]))
}

/// Whether one that joins the memory of the process in the slot `idx` is to stop with those there.
pub(super) fn is_any_held(table: &Table, idx: usize) -> bool {
    any(table, idx, |proc| proc.stops.is_held)
}

/// Ask all that have the memory of the process in the slot `idx` to stop.
fn ask_all(table: &mut Table, idx: usize) {
    let _ = for_all(table, idx, |table, i| {
        ask(&mut table.procs[i]);
        table.procs[i].stops.is_held = true;
        if let Some(cpu) = table.procs[i].cpu.filter(|&cpu| cpu != mach().cpu) {
            interrupt_cpu(cpu);
        }
        Ok(())
    });
}

/// Ask all but the process in the slot `idx` to stop that have its memory, since nobody waits for
/// them any more.
fn hold_others(table: &mut Table, idx: usize) {
    let (is_asked, is_held) = (table.procs[idx].stops.is_asked, table.procs[idx].stops.is_held);
    ask_all(table, idx);
    (table.procs[idx].stops.is_asked, table.procs[idx].stops.is_held) = (is_asked, is_held);
}

/// Go on with the wait for all that have the memory of the process in the slot `idx`: ask them to
/// stop once one has, and end the wait when all are still.
fn look_at_all(table: &mut Table, idx: usize) {
    if any(table, idx, |proc| matches!(proc.state, State::Stopped | State::Broken)) {
        ask_all(table, idx);
    }
    if !any(table, idx, |proc| !is_still(proc)) {
        tell(table, idx, Ok(()));
    }
}

/// Have the process in the slot `idx`, which is about to leave its memory to others, be none of
/// those that are stopped together, and go on with the wait for the others.  When there are none
/// it stays as it is.
pub(super) fn leave_others(table: &mut Table, idx: usize) {
    let is_other = |&i: &usize| i != idx && shares(table, i, idx);
    let Some(other) = (0..NPROC).find(is_other) else { return };
    let stops = &mut table.procs[idx].stops;
    if core::mem::take(&mut stops.is_held) {
        stops.is_asked = false;
    }
    if stops.is_for_all && core::mem::take(&mut stops.waiter) != 0 {
        let membership = core::mem::replace(&mut table.procs[idx].membership, Membership::Left);
        look_at_all(table, other);
        table.procs[idx].membership = membership;
    }
}

/// [Leave](leave_others) the others for another program, and take a step back that this ends, and a
/// trace of one that was held with them, since who debugs the others looks at this one no more and
/// wouldn't start it.  Who waits for that is told [`ERR_NOT_STOPPED`].
pub(super) fn leave_for_program(table: &mut Table, idx: usize) {
    if !(0..NPROC).any(|i| i != idx && shares(table, i, idx)) {
        return;
    }
    let is_held = table.procs[idx].stops.is_held;
    leave_others(table, idx);
    let stops = &mut table.procs[idx].stops;
    if stops.steps || is_held && stops.trace != Trace::No {
        (stops.steps, stops.trace) = (false, Trace::No);
        tell(table, idx, Err(ERR_NOT_STOPPED));
    }
}

/// Forget all that debuggers want of the running process in the slot `idx`, which gets another
/// user, and end a wait for it with [`ERR_PERM`], for the host's owner too, who may begin again.
pub(super) fn forget(table: &mut Table, idx: usize) {
    let stops = &mut table.procs[idx].stops;
    stops.take_back();
    (stops.trapped, stops.hangs, stops.is_held) = (None, false, false);
    tell(table, idx, Err(ERR_PERM));
}

/// End the wait for the process in the slot `idx`, which its CPU has just let go of, when it is
/// still, and all others are if that waits for all.
pub(super) fn tell_if_still(table: &mut Table, idx: usize) {
    let stops = &table.procs[idx].stops;
    if stops.is_for_all && stops.waiter != 0 {
        look_at_all(table, idx);
    } else if is_still(&table.procs[idx]) {
        tell(table, idx, Ok(()));
    }
}

/// The slot of the live process `pid`, which must not be the kernel's.
fn user_slot(table: &Table, pid: Pid) -> crate::Result<usize> {
    let is_it = |proc: &Proc| proc.is_live() && proc.pid == pid;
    let idx = table.procs.iter().position(is_it).ok_or(ERR_GONE)?;
    if table.procs[idx].space.is_some() { Ok(idx) } else { Err(ERR_PERM) }
}

/// Have the process in the slot `idx`, which must be stopped, go on.
pub(super) fn go_on(table: &mut Table, idx: usize) -> crate::Result<()> {
    let proc = &mut table.procs[idx];
    if proc.state != State::Stopped {
        return Err(ERR_NOT_STOPPED);
    }
    proc.stops.passes_note |= proc.stops.why == Why::Note;
    table.make_ready(idx);
    Ok(())
}

/// Have the process `pid` go on, or take back a stop, a step or a trace that has not come yet.  Who
/// waits for it is told [`ERR_NOT_STOPPED`].
pub fn start(pid: Pid) -> crate::Result<()> {
    with_table(|table| {
        let idx = user_slot(table, pid)?;
        let stops = &table.procs[idx].stops;
        let ends_wait_for_all = stops.is_for_all && stops.waiter != 0;
        start_in(table, idx)?;
        if ends_wait_for_all {
            hold_others(table, idx);
        }
        Ok(())
    })
}

/// [`start`] the process in the slot `idx`.
fn start_in(table: &mut Table, idx: usize) -> crate::Result<()> {
    let stops = &mut table.procs[idx].stops;
    stops.is_held = false;
    let is_trapped = stops.trapped.take().is_some();
    let was_to_stop = stops.is_pending() || is_trapped;
    stops.take_back();
    if !was_to_stop {
        go_on(table, idx)?;
    }
    tell(table, idx, Err(ERR_NOT_STOPPED));
    Ok(())
}

/// The slot of the live process `pid`, when the running process may control all that have its memory.
/// One that has left that memory to others is as good as gone.
fn slot_for_all(table: &mut Table, pid: Pid) -> crate::Result<usize> {
    let idx = user_slot(table, pid)?;
    if table.procs[idx].membership == Membership::Left
        && (0..NPROC).any(|i| i != idx && shares(table, i, idx))
    {
        return Err(ERR_GONE);
    }
    let own = up().and_then(|me| table.slot_of(me));
    for_all(table, idx, |table, i| {
        let may = own.is_none_or(|own| own == i || user::may_control(table, own, i));
        may.then_some(()).ok_or(ERR_PERM)
    })?;
    Ok(idx)
}

/// [`start`] all that have the memory of the process `pid`.  Fails with [`ERR_NOT_STOPPED`] when
/// none was stopped or to stop.
pub fn start_all(pid: Pid) -> crate::Result<()> {
    with_table(|table| {
        let idx = slot_for_all(table, pid)?;
        let mut result = Err(ERR_NOT_STOPPED);
        for_all(table, idx, |table, i| {
            result = result.or(start_in(table, i));
            Ok(())
        })?;
        result
    })
}

/// Ask all that have the memory of the process `pid` to stop, and wait until all are still.
pub fn stop_all(pid: Pid) -> crate::Result<()> {
    wait_for_all(pid, false, |table, idx| {
        ask_all(table, idx);
        Ok(())
    })
}

/// Have all go on that have the memory of the process `pid`, at least one of which must be stopped.
/// Wait until one stops or is kept after a fault, ask the others to stop, and wait until all are
/// still again.  When the wait is interrupted all are asked to stop.
pub fn start_all_and_wait(pid: Pid) -> crate::Result<()> {
    wait_for_all(pid, true, |table, idx| {
        if !any(table, idx, |proc| proc.state == State::Stopped) {
            return Err(ERR_NOT_STOPPED);
        }
        for_all(table, idx, |table, i| {
            table.procs[i].stops.is_held = false;
            if table.procs[i].state == State::Stopped {
                return go_on(table, i);
            }
            let stops = &mut table.procs[i].stops;
            stops.trapped = None;
            stops.take_back();
            Ok(())
        })
    })
}

/// The pids of all that have the memory `space`, the lowest first, or none once it is gone.  Fails
/// with [`ERR_PERM`] when the running process may not control one of them.
pub fn members(space: Option<SpaceId>) -> crate::Result<Vec<Pid>> {
    let mut pids = Vec::new();
    pids.try_reserve_exact(NPROC).map_err(|_| crate::dev::ERR_NOMEM)?;
    with_table(|table| {
        let own = up().and_then(|me| table.slot_of(me));
        for (i, proc) in table.procs.iter().enumerate() {
            let number = proc.space.as_deref().map(Space::number);
            if number.is_none() || number != space || proc.membership == Membership::Left {
                continue;
            }
            if own.is_some_and(|own| own != i && !user::may_control(table, own, i)) {
                return Err(ERR_PERM);
            }
            pids.push(proc.pid);
        }
        Ok(())
    })?;
    pids.sort_unstable();
    Ok(pids)
}

/// Have the process `pid` stop after each exec, before the first instruction, or no more.
pub fn set_hang(pid: Pid, hangs: bool) -> crate::Result<()> {
    with_table(|table| {
        let idx = user_slot(table, pid)?;
        table.procs[idx].stops.hangs = hangs;
        Ok(())
    })
}

/// Have `proc` stop at its next way to user mode, unless it has stopped.
fn ask(proc: &mut Proc) {
    proc.stops.is_asked = !matches!(proc.state, State::Stopped | State::Broken);
}

/// Ask the process `pid` to stop, unless it has, and wait until it is still.
pub fn stop(pid: Pid) -> crate::Result<()> {
    wait_after(pid, false, |table, idx| {
        ask(&mut table.procs[idx]);
        Ok(())
    })
}

/// Wait until the process `pid` is still, or fail with [`ERR_GONE`] once it has ended.
pub fn wait_stopped(pid: Pid) -> crate::Result<()> {
    wait_after(pid, false, |_, _| Ok(()))
}

/// Have the process `pid`, which must be stopped, go on, and wait until it is still again.  When the
/// wait is interrupted the process is asked to stop.
pub fn start_and_wait(pid: Pid) -> crate::Result<()> {
    wait_after(pid, true, |table, idx| {
        table.procs[idx].stops.is_held = false;
        go_on(table, idx)
    })
}

/// Have the process `pid`, which must be stopped, go on for one instruction, and wait until it is
/// still again.  A system call is one, however long it takes, but from the entry of a call this
/// does that and one instruction more.  When the wait is interrupted the process is asked to stop.
pub fn step(pid: Pid) -> crate::Result<()> {
    wait_after(pid, true, |table, idx| {
        go_on(table, idx)?;
        let proc = &mut table.procs[idx];
        proc.stops.steps = true;
        crate::arch::set_user_step(proc.stack.expect("stop: a stopped process has a stack"));
        Ok(())
    })
}

/// Do `first` with the slot of the process `pid`, and wait in the same hold of the table lock, so
/// that no stop is missed, until the process is still.  Nothing is done while another waits.  When
/// `asks` says so, a wait that is interrupted leaves a stop that is to come.
pub(super) fn wait_after(
    pid: Pid,
    asks: bool,
    first: impl FnOnce(&mut Table, usize) -> crate::Result<()>,
) -> crate::Result<()> {
    let me = up().expect("stop: no process to wait");
    let is_over = with_table(|table| {
        let idx = user_slot(table, pid)?;
        if table.procs[idx].stops.waiter != 0 {
            return Err(ERR_IN_USE);
        }
        first(table, idx)?;
        if is_still(&table.procs[idx]) {
            return Ok(true);
        }
        let stops = &mut table.procs[idx].stops;
        (stops.waiter, stops.is_for_all) = (me, false);
        Ok(false)
    })?;
    if is_over { Ok(()) } else { wait_until_told(me, asks) }
}

/// As [`wait_after`], but for all that have the memory of the process `pid`.  `first` has the slot of
/// that one.
fn wait_for_all(
    pid: Pid,
    asks: bool,
    first: impl FnOnce(&mut Table, usize) -> crate::Result<()>,
) -> crate::Result<()> {
    let me = up().expect("stop: no process to wait");
    let is_over = with_table(|table| {
        let idx = slot_for_all(table, pid)?;
        if any(table, idx, |proc| proc.stops.waiter != 0) {
            return Err(ERR_IN_USE);
        }
        first(table, idx)?;
        if !any(table, idx, |proc| !is_still(proc)) {
            return Ok(true);
        }
        for_all(table, idx, |table, i| {
            let stops = &mut table.procs[i].stops;
            (stops.waiter, stops.is_for_all) = (me, true);
            Ok(())
        })?;
        Ok(false)
    })?;
    if is_over { Ok(()) } else { wait_until_told(me, asks) }
}

/// Wait until the running process `me` is told of the end of its wait.  When that is interrupted,
/// those it waits for are asked to stop if `asks`.
fn wait_until_told(me: Pid, asks: bool) -> crate::Result<()> {
    loop {
        let ended = with_table(|table| {
            let own = table.slot_of(me).expect("stop: process has no slot");
            if let Some(result) = table.procs[own].stops.told.take() {
                return Some(result);
            }
            if table.procs[own].must_wake() {
                end_wait(table, me, asks);
                return Some(Err(ERR_INTERRUPTED));
            }
            crate::sleep::sleep_process(table, me, Wait::Interruptible, None);
            None
        });
        match ended {
            Some(result) => return result,
            None => sched(),
        }
    }
}

/// Why the live process `pid` is stopped or will be, or `None` when it is not.
pub fn stop_reason(pid: Pid) -> crate::Result<Option<Reason>> {
    info::with_live(pid, |proc| {
        if proc.state == State::Broken {
            return Ok(Some(Reason::Broken(proc.reason)));
        }
        if proc.state != State::Stopped {
            return Ok(proc.stops.is_pending().then_some(Reason::Pending));
        }
        Ok(match proc.stops.why {
            Why::Breakpoint => Some(Reason::Breakpoint),
            Why::Step => Some(Reason::Step),
            Why::Entry => Some(Reason::Call),
            Why::Done => Some(Reason::CallDone),
            Why::Asked => Some(Reason::Asked),
            Why::Exec => Some(Reason::Exec),
            Why::Note => proc.notes.as_ref().and_then(|notes| notes.oldest()).map(Reason::Note),
        })
    })
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::rc::Rc;
    use std::string::String;
    use std::sync::MutexGuard;

    use super::*;
    use crate::arch::{at_next_switch, take_test_steps};
    use crate::proc::note::{before_user, post};
    use crate::proc::tests::set_running;

    /// The CPU of the process that is debugged.
    const CPU: usize = 1;

    /// A process that debugs, which runs, and one that runs its program on another CPU.
    fn setup() -> (MutexGuard<'static, ()>, Pid, Pid) {
        let guard = lock_for_test();
        reset_for_test();
        run_for_test("debugger");
        let target = child();
        with_proc(target, |proc| {
            (proc.state, proc.cpu, proc.has_registers) = (State::Running, Some(CPU), true);
        });
        let me = up().expect("a process");
        set_running(me);
        (guard, me, target)
    }

    fn child() -> Pid {
        let aspace = crate::arch::aspace_make().expect("a space");
        uproc("target", aspace, Segments::new(), 0, 0, None)
    }

    fn with_proc<R>(pid: Pid, f: impl FnOnce(&mut Proc) -> R) -> R {
        info::with_live(pid, |proc| Ok(f(proc))).expect("it lives")
    }

    fn state(pid: Pid) -> State {
        with_proc(pid, |proc| proc.state)
    }

    /// The process `pid` comes to its way to user mode, and `then` runs when it switches away.
    fn enter(pid: Pid, then: impl FnOnce() + 'static) {
        set_running(pid);
        at_next_switch(then);
        before_user(Some(0));
        crate::arch::splx(crate::arch::IntrStatus::Enabled);
    }

    /// As [`enter`], and give what the process ends with.
    fn dies(pid: Pid, then: impl FnOnce() + 'static) -> String {
        assert!(catch_unwind(AssertUnwindSafe(|| enter(pid, then))).is_err(), "it goes on");
        status_for_test(pid).expect("it ended")
    }

    /// The CPU of the process `pid` lets go of it.
    fn leave(pid: Pid) {
        sched::after_switch(pid, crate::arch::splhi());
    }

    fn reason(pid: Pid) -> Option<Why> {
        stop_reason(pid).expect("it lives").map(|reason| match reason {
            Reason::Pending | Reason::Broken(_) => panic!("it has not stopped"),
            Reason::Breakpoint => Why::Breakpoint,
            Reason::Step => Why::Step,
            Reason::Call => Why::Entry,
            Reason::CallDone => Why::Done,
            Reason::Asked => Why::Asked,
            Reason::Exec => Why::Exec,
            Reason::Note(_) => Why::Note,
        })
    }

    fn is_pending(pid: Pid) -> bool {
        matches!(stop_reason(pid), Ok(Some(Reason::Pending)))
    }

    /// A process in its program stops on its next way there, the wait is over once no CPU has it,
    /// and it stays until it is started.  Whoever waited is told of the stop though the process
    /// goes on before the other has run.
    #[test]
    fn a_running_process_stops() {
        let (_guard, me, target) = setup();
        at_next_switch(move || {
            assert!(is_asleep(me) && is_pending(target));
            enter(target, move || {
                assert!(state(target) == State::Stopped && reason(target) == Some(Why::Asked));
                assert!(is_asleep(me), "a CPU still has the process");
                assert_eq!(registers(target), Err(ERR_RUNNING));
                leave(target);
                assert!(!is_asleep(me) && registers(target).is_ok());

                set_running(me);
                assert_eq!((stop(target), wait_stopped(target)), (Ok(()), Ok(())));
                assert_eq!((start(target), start(target)), (Ok(()), Err(ERR_NOT_STOPPED)));
                assert_eq!(start_and_wait(target), Err(ERR_NOT_STOPPED));
                assert!(state(target) == State::Ready && reason(target).is_none());
            });
            enter(target, || panic!("it stopped twice"));
            set_running(me);
        });
        assert_eq!(stop(target), Ok(()));
    }

    /// A process that is asleep is not woken for a stop and is still at once, or when its CPU has
    /// let go of it.  A start takes the stop back.
    #[test]
    fn a_sleeping_process_is_still() {
        let (_guard, me, target) = setup();
        with_proc(target, |proc| proc.be_still_for_test());
        for _ in 0..2 {
            assert_eq!(stop(target), Ok(()));
            assert!(state(target) == State::Sleeping && is_pending(target));
        }
        assert_eq!((start(target), start(target)), (Ok(()), Err(ERR_NOT_STOPPED)));
        assert!(!is_pending(target));

        with_proc(target, |proc| proc.cpu = Some(CPU));
        at_next_switch(move || {
            assert!(is_asleep(me));
            leave(target);
            assert!(!is_asleep(me));
            set_running(me);
        });
        assert_eq!(stop(target), Ok(()));
        assert!(with_proc(target, |proc| proc.cpu.is_none()), "nobody waited for the CPU");
    }

    /// A wait goes on while the process sleeps and nobody has asked it to stop.
    #[test]
    fn a_wait_alone_is_not_over_in_a_sleep() {
        let (_guard, me, target) = setup();
        with_proc(target, |proc| proc.be_still_for_test());
        at_next_switch(move || {
            assert!(is_asleep(me));
            kill_for_test(me);
            set_running(me);
        });
        assert_eq!(wait_stopped(target), Err(ERR_INTERRUPTED));
    }

    /// A child of a fork hangs as its parent does, and is not to stop as that is.  The next
    /// process in a slot has nothing of the one before.
    #[test]
    fn what_a_new_process_has() {
        let (_guard, me, target) = setup();
        with_proc(me, |proc| (proc.stops.hangs, proc.stops.is_asked) = (true, true));
        let forked = rfork(RFPROC, 0).expect("a child");
        let wants = |pid| with_proc(pid, |proc| (proc.stops.hangs, proc.stops.is_asked));
        assert_eq!(wants(forked), (true, false));

        with_proc(target, |proc| (proc.stops.hangs, proc.stops.is_asked) = (true, true));
        let slot = |pid| with_table(|table| table.slot_of(pid));
        let old = slot(target);
        end_for_test(target);
        wait(target).expect("it ended");
        let next = child();
        assert_eq!((slot(next), wants(next)), (old, (false, false)));
    }

    /// Only the note that a process was stopped for is delivered without another stop.
    #[test]
    fn the_next_note_stops_again() {
        let (_guard, me, target) = setup();
        with_proc(target, |proc| proc.stops.passes_note = true);
        enter(target, || panic!("it has no reason to stop"));
        post(target, &Note::new(b"next").expect("a note")).expect("it lives");
        with_proc(target, |proc| proc.stops.waiter = me);
        let has_stopped = Rc::new(Cell::new(false));
        let sink = Rc::clone(&has_stopped);
        let then = move || {
            assert_eq!(reason(target), Some(Why::Note));
            sink.set(true);
            leave(target);
            assert_eq!(start(target), Ok(()));
            set_running(target);
        };
        assert_eq!((dies(target, then).as_str(), has_stopped.get()), ("next", true));
    }

    /// A process that asks itself to stop goes on in its call, and stops after it.
    #[test]
    fn a_process_stops_itself() {
        let (_guard, me, _target) = setup();
        at_next_switch(move || {
            assert!(is_asleep(me));
            leave(me);
            assert!(!is_asleep(me));
            set_running(me);
        });
        assert_eq!(stop(me), Ok(()));
        enter(me, move || {
            assert_eq!(reason(me), Some(Why::Asked));
            assert_eq!(start(me), Ok(()));
            set_running(me);
        });
    }

    /// While one waits a second is refused, with nothing done.  A wait that is interrupted leaves
    /// the stop to come, and lets another wait.
    #[test]
    fn one_process_waits_at_a_time() {
        let (_guard, me, target) = setup();
        let second = child();
        at_next_switch(move || {
            set_running(second);
            assert_eq!([stop(target), wait_stopped(target)], [Err(ERR_IN_USE); 2]);
            kill_for_test(me);
            assert!(!is_asleep(me));
            set_running(me);
        });
        assert_eq!(stop(target), Err(ERR_INTERRUPTED));
        assert!(is_pending(target));

        at_next_switch(move || {
            leave(target);
            set_running(second);
        });
        with_proc(target, |proc| proc.state = State::Sleeping);
        set_running(second);
        assert_eq!(wait_stopped(target), Ok(()));
    }

    /// Whoever waits is told when another starts the process, and when it ends.
    #[test]
    fn a_wait_ends_without_a_stop() {
        let (_guard, me, target) = setup();
        let second = child();
        at_next_switch(move || {
            set_running(second);
            assert_eq!(start(target), Ok(()));
            assert!(!is_asleep(me));
            set_running(me);
        });
        assert_eq!(stop(target), Err(ERR_NOT_STOPPED));
        assert!(!is_pending(target));

        at_next_switch(move || {
            assert_eq!(kill(target), Ok(()));
            assert!(is_asleep(me));
            assert_eq!(dies(target, || {}), "killed");
            assert!(!is_asleep(me));
            set_running(me);
        });
        assert_eq!(stop(target), Err(ERR_GONE));
        let kernel = kproc("kernel", |_| {}, 0);
        for ask in [stop, wait_stopped, start, start_and_wait, |pid| set_hang(pid, true)] {
            assert_eq!((ask(target), ask(kernel)), (Err(ERR_GONE), Err(ERR_PERM)));
        }
    }

    /// A kill ends a process that is stopped, and one that is to stop.
    #[test]
    fn a_stopped_process_can_be_killed() {
        let (_guard, me, target) = setup();
        with_proc(target, |proc| proc.stops.is_asked = true);
        let then = move || {
            leave(target);
            post(target, &Note::new(b"no matter").expect("a note")).expect("it lives");
            assert_eq!(state(target), State::Stopped);
            set_running(me);
            assert_eq!(kill(target), Ok(()));
            assert_eq!(state(target), State::Ready);
            set_running(target);
        };
        assert_eq!(dies(target, then), "killed");
    }

    /// A note stops a process only while somebody waits, and is delivered after the start, though
    /// somebody waits again and a stop came between.
    #[test]
    fn a_note_stops_a_process_that_is_waited_for() {
        for is_asked_again in [false, true] {
            let (_guard, me, target) = setup();
            post(target, &Note::new(b"first\nline").expect("a note")).expect("it lives");
            with_proc(target, |proc| proc.stops.waiter = me);
            let wait_again = move || {
                assert_eq!(reason(target), Some(Why::Note));
                let Ok(Some(Reason::Note(note))) = stop_reason(target) else { panic!("no note") };
                assert_eq!(note.first_line(), "first");
                leave(target);
                assert_eq!(start(target), Ok(()));
                with_proc(target, |proc| {
                    proc.stops.waiter = me;
                    proc.stops.is_asked = is_asked_again;
                });
                set_running(target);
                if is_asked_again {
                    at_next_switch(move || {
                        assert_eq!(reason(target), Some(Why::Asked));
                        assert_eq!(start(target), Ok(()));
                        with_proc(target, |proc| proc.stops.waiter = me);
                        set_running(target);
                    });
                }
            };
            assert_eq!(dies(target, wait_again), "first\nline");
        }
        let (_guard, _me, target) = setup();
        post(target, &Note::new(b"alone").expect("a note")).expect("it lives");
        assert_eq!(dies(target, || {}), "alone");
    }

    /// A process at a breakpoint stops when somebody waits or a stop is pending, which that uses
    /// up, and comes to it again after a start.  Else it is not to stop.
    #[test]
    fn a_breakpoint_stops_a_process_that_is_waited_for() {
        let (_guard, me, target) = setup();
        let at_breakpoint = move || {
            set_running(target);
            stop_at_breakpoint()
        };
        assert!(!at_breakpoint());
        enter(target, || panic!("nobody waits for it"));

        with_proc(target, |proc| proc.stops.is_asked = true);
        for waits in [false, true] {
            with_proc(target, |proc| proc.stops.waiter = if waits { me } else { 0 });
            assert!(at_breakpoint());
            enter(target, move || {
                assert_eq!(reason(target), Some(Why::Breakpoint));
                leave(target);
                assert_eq!((start(target), state(target)), (Ok(()), State::Ready));
                set_running(target);
            });
        }
        for (waits, asks) in [(false, true), (true, false), (true, true)] {
            with_proc(target, |proc| {
                (proc.stops.waiter, proc.stops.is_asked) = (if waits { me } else { 0 }, asks);
            });
            assert!(at_breakpoint());
            set_running(me);
            assert_eq!(start(target), Ok(()));
            enter(target, || panic!("it stopped after a start"));
        }
        set_running(me);
        assert_eq!(start(target), Err(ERR_NOT_STOPPED));
        assert!(!at_breakpoint());
        with_proc(target, |proc| proc.stops.is_asked = true);
        enter(target, move || {
            assert_eq!(reason(target), Some(Why::Asked));
            leave(target);
            assert_eq!(start(target), Ok(()));
            set_running(target);
        });
    }

    /// Have the process `pid`, which is in its program, make a call that gives 5, and `then` run
    /// when it stops before that.  Gives what comes back and whether the call was done.
    fn calls(pid: Pid, then: Option<impl FnOnce() + 'static>) -> (u64, bool) {
        set_running(pid);
        if let Some(then) = then {
            at_next_switch(then);
        }
        let status = crate::arch::splhi();
        let is_done = Cell::new(false);
        let result = call(
            || CALL,
            || {
                is_done.set(true);
                5
            },
        );
        crate::arch::splx(status);
        (result, is_done.get())
    }

    /// What `target` is known to be in or to have done.
    fn call_of(target: Pid) -> Option<Call> {
        traced(target).expect("it lives").map(|traced| traced.call)
    }

    const CALL: Call =
        Call { number: 8, args: [1, 2, 3, 4, 5, 6], pc: 0x7000, started: 0, ended: None };

    /// A process that is traced stops before its next call, not on another way to its program, and
    /// from there at the end of the call.  Then its program goes on without a stop.
    #[test]
    fn a_trace_stops_at_both_ends_of_a_call() {
        let (_guard, me, target) = setup();
        assert_eq!(trace(target), Err(ERR_NOT_STOPPED));
        with_proc(target, |proc| (proc.state, proc.cpu) = (State::Stopped, None));
        at_next_switch(move || {
            assert!(is_pending(target));
            with_proc(target, |proc| proc.cpu = Some(CPU));
            enter(target, || panic!("it stopped before the call"));
            let stopped = move || {
                assert_eq!(registers(target), Err(ERR_RUNNING));
                leave(target);
                set_running(me);
            };
            calls(target, Some(stopped));
        });
        assert_eq!(trace(target), Ok(()));
        assert_eq!((reason(target), call_of(target)), (Some(Why::Entry), Some(CALL)));

        at_next_switch(move || {
            assert!(is_pending(target));
            with_proc(target, |proc| proc.cpu = Some(CPU));
            enter(target, move || {
                leave(target);
                set_running(me);
            });
        });
        assert_eq!(trace(target), Ok(()));
        assert_eq!((state(target), reason(target)), (State::Stopped, Some(Why::Done)));
        assert!(call_of(target).is_some());

        assert_eq!(start(target), Ok(()));
        enter(target, || panic!("it stopped twice"));
        assert_eq!(call_of(target), None);
        assert_eq!(calls(target, None::<fn()>), (5, true));
    }

    /// A process that is started before a call does it, and is then not traced any more.  One that
    /// is killed there doesn't do it.  A start takes the trace back when the process has not
    /// stopped.
    #[test]
    fn a_traced_call_is_done_once_or_not_at_all() {
        let (_guard, me, target) = setup();
        let trace_it = move || {
            with_proc(target, |proc| proc.stops.trace = Trace::ToEntry);
            enter(target, || panic!("it stopped before the call"));
        };
        trace_it();
        let started = move || {
            leave(target);
            set_running(me);
            assert_eq!(start(target), Ok(()));
            set_running(target);
        };
        assert_eq!(calls(target, Some(started)), (5, true));
        assert!(call_of(target).is_some_and(|call| call.ended.is_some_and(|(is, _)| is == 5)));
        enter(target, || panic!("it stopped after the call"));
        assert_eq!((call_of(target), calls(target, None::<fn()>)), (None, (5, true)));
        let status = crate::arch::splhi();
        assert_eq!(call(|| panic!("a call that nobody traces is recorded"), || 5), 5);
        crate::arch::splx(status);

        trace_it();
        set_running(me);
        assert_eq!((start(target), start(target)), (Ok(()), Err(ERR_NOT_STOPPED)));
        assert_eq!(calls(target, None::<fn()>), (5, true));

        trace_it();
        let killed = move || {
            leave(target);
            kill_for_test(target);
            set_running(target);
        };
        assert_eq!(calls(target, Some(killed)), (u64::MAX, false));
    }

    /// A stop that is asked for is used up by the one at a call, at both ends.  A process that is
    /// killed just before a call doesn't stop there, as nobody would start it.  A wait that is
    /// interrupted leaves a stop that is to come.
    #[test]
    fn a_trace_goes_with_a_stop_and_a_kill() {
        let (_guard, me, target) = setup();
        let mark = |trace| {
            with_proc(target, |proc| (proc.stops.trace, proc.stops.is_asked) = (trace, true));
        };
        mark(Trace::ToEntry);
        assert!(with_proc(target, |proc| is_to_stop_at(proc, CALL)));
        assert!(!with_proc(target, |proc| proc.stops.is_pending()));
        mark(Trace::ToEnd);
        assert!(with_proc(target, is_to_stop));
        assert_eq!(reason(target), Some(Why::Done));
        assert!(!with_proc(target, |proc| proc.stops.is_pending()));

        with_proc(target, |proc| (proc.state, proc.cpu) = (State::Stopped, None));
        at_next_switch(move || {
            kill_for_test(me);
            set_running(me);
        });
        assert_eq!(trace(target), Err(ERR_INTERRUPTED));
        assert!(with_proc(target, |proc| proc.stops.is_asked));

        let (_guard, _me, target) = {
            drop(_guard);
            setup()
        };
        with_proc(target, |proc| proc.stops.trace = Trace::ToEntry);
        kill_for_test(target);
        assert!(!with_proc(target, |proc| is_to_stop_at(proc, CALL)));
    }

    /// A note under a trace is delivered without a stop, though somebody waits.  A child of a
    /// process that is traced is so from its first call on, wherever the parent is.
    #[test]
    fn a_trace_lets_notes_pass_and_is_inherited() {
        let (_guard, me, target) = setup();
        post(target, &Note::new(b"x").expect("a note")).expect("it lives");
        for (trace, of_child, stops) in [
            (Trace::ToEntry, Trace::ToEntry, false),
            (Trace::ToEnd, Trace::ToEntry, true),
            (Trace::No, Trace::No, true),
        ] {
            with_proc(target, |proc| {
                (proc.stops.waiter, proc.stops.trace) = (me, trace);
                let child = proc.stops.inherited();
                assert!(child.trace == of_child && child.call.is_none());
                assert_eq!(is_to_stop(proc), stops);
            });
        }
        assert_eq!(reason(target), Some(Why::Note));
    }

    /// Have the process `me` wait for a step of `target`, which `then` makes on its CPU.
    fn step_and(me: Pid, target: Pid, then: impl FnOnce() + 'static) -> crate::Result<()> {
        set_running(me);
        with_proc(target, |proc| (proc.state, proc.cpu) = (State::Stopped, None));
        at_next_switch(move || {
            assert_eq!(state(target), State::Ready);
            with_proc(target, |proc| proc.cpu = Some(CPU));
            then();
        });
        step(target)
    }

    /// A step sets the frame once, has every return trap until the instruction is done, and then
    /// the process stops, once.  A trap that nobody wants any more does nothing.
    #[test]
    fn a_step_ends_with_a_stop() {
        let (_guard, me, target) = setup();
        take_test_steps();
        assert_eq!(step(target), Err(ERR_NOT_STOPPED));
        assert_eq!(take_test_steps(), (0, 0));

        let done = step_and(me, target, move || {
            for _ in 0..2 {
                enter(target, || panic!("it stopped before the instruction"));
            }
            assert_eq!(take_test_steps(), (1, 2));
            stop_after_step();
            enter(target, move || {
                leave(target);
                set_running(me);
            });
        });
        assert_eq!(done, Ok(()));
        assert_eq!((reason(target), start(target)), (Some(Why::Step), Ok(())));
        set_running(target);
        stop_after_step();
        enter(target, || panic!("it stopped though it doesn't step"));
        assert_eq!(take_test_steps(), (0, 0));
    }

    /// A breakpoint, a note or a stop that comes first ends the step.  A start takes it back, and a
    /// wait that is interrupted leaves it, with a stop that is to come.
    #[test]
    fn a_step_ends_with_any_stop() {
        for why in [Why::Breakpoint, Why::Note, Why::Asked] {
            let (_guard, me, target) = setup();
            let done = step_and(me, target, move || {
                set_running(target);
                match why {
                    Why::Breakpoint => assert!(stop_at_breakpoint()),
                    Why::Note => post(target, &Note::new(b"x").expect("a note")).expect("it lives"),
                    _ => with_proc(target, |proc| proc.stops.is_asked = true),
                }
                enter(target, move || {
                    leave(target);
                    set_running(me);
                });
            });
            assert_eq!((done, reason(target)), (Ok(()), Some(why)));
            assert!(!with_proc(target, |proc| proc.stops.steps));
        }

        let (_guard, me, target) = setup();
        let done = step_and(me, target, move || {
            set_running(me);
            assert!(is_pending(target));
            assert_eq!(start(target), Ok(()));
        });
        assert_eq!((done, is_pending(target)), (Err(ERR_NOT_STOPPED), false));
        set_running(target);
        stop_after_step();
        enter(target, || panic!("the step was taken back"));

        let done = step_and(me, target, move || {
            kill_for_test(me);
            set_running(me);
        });
        assert_eq!((done, is_pending(target)), (Err(ERR_INTERRUPTED), true));
    }

    /// An interrupted wait leaves a process that it had started with a stop that is to come, and one
    /// that it only waited for as it was.  One that has stopped by then, though its CPU still has it,
    /// goes on at the next start.
    #[test]
    fn an_interrupted_start_leaves_a_stop() {
        for starts in [false, true] {
            let (_guard, me, target) = setup();
            with_proc(target, |proc| {
                if starts {
                    (proc.state, proc.cpu) = (State::Stopped, None);
                }
            });
            at_next_switch(move || {
                kill_for_test(me);
                set_running(me);
            });
            let wait = if starts { start_and_wait } else { wait_stopped };
            assert_eq!(wait(target), Err(ERR_INTERRUPTED));
            assert_eq!(is_pending(target), starts);
        }

        let (_guard, me, target) = setup();
        with_proc(target, |proc| (proc.state, proc.cpu) = (State::Stopped, None));
        at_next_switch(move || {
            with_proc(target, |proc| (proc.state, proc.cpu) = (State::Stopped, Some(CPU)));
            kill_for_test(me);
            set_running(me);
        });
        assert_eq!(start_and_wait(target), Err(ERR_INTERRUPTED));
        assert_eq!((start(target), state(target)), (Ok(()), State::Ready));
    }

    /// The program of a new user doesn't stop for the debugger of the last.
    #[test]
    fn a_change_of_user_ends_the_stop_after_an_exec() {
        let _lock = lock_for_test();
        reset_for_test();
        drop(run_for_test("a"));
        let me = up().expect("it runs");
        set_hang(me, true).expect("it lives");
        become_user(User::new(b"ann").expect("a name")).expect("the owner may");
        assert!(!with_proc(me, |proc| proc.stops.hangs));
        reset_for_test();
    }

    /// A process that hangs stops once for each program, and one that has no frame yet does not
    /// stop.
    #[test]
    fn a_process_hangs_after_an_exec() {
        let (_guard, _me, target) = setup();
        assert_eq!(set_hang(target, true), Ok(()));
        enter(target, || panic!("it has the program that it had"));
        with_proc(target, |proc| proc.has_registers = false);
        enter(target, move || {
            assert_eq!(reason(target), Some(Why::Exec));
            leave(target);
            assert!(registers(target).is_ok());
            assert_eq!(start(target), Ok(()));
            set_running(target);
        });
        assert!(with_proc(target, |proc| proc.stops.inherited().hangs));

        with_proc(target, |proc| (proc.has_registers, proc.stops.is_asked) = (false, true));
        set_running(target);
        before_user(None);
        crate::arch::splx(crate::arch::IntrStatus::Enabled);
        assert!(is_pending(target));

        with_proc(target, |proc| (proc.has_registers, proc.stops.is_asked) = (false, false));
        assert_eq!(set_hang(target, false), Ok(()));
        enter(target, || panic!("it hangs no more"));
    }

    /// A process that becomes another user is no more its debugger's, whoever waits for it is told,
    /// and nothing that was asked of it is left.
    #[test]
    fn a_new_user_forgets_the_debugger() {
        let (_guard, me, target) = setup();
        with_proc(target, |proc| {
            let stops = &mut proc.stops;
            (stops.is_asked, stops.steps, stops.hangs) = (true, true, true);
            stops.is_held = true;
            (stops.trace, stops.trapped, stops.waiter) = (Trace::ToEntry, Some(Why::Step), me);
        });
        set_running(target);
        become_user(User::new(b"ann").expect("a name")).expect("the owner may");
        with_proc(target, |proc| {
            assert!(!proc.stops.is_pending() && !proc.stops.hangs && !proc.stops.is_held);
            assert_eq!((proc.stops.trapped, proc.stops.waiter), (None, 0));
        });
        assert_eq!(with_proc(me, |proc| proc.stops.told), Some(Err(ERR_PERM)));
        reset_for_test();
    }
}
