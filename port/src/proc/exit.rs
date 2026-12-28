use super::*;
use crate::arch::{IntrStatus, splx};
use crate::dev::{ERR_INTERRUPTED, ERR_PERM};

/// End the running process with `reason`: close its files, mark it dead or
/// a zombie, and switch to the scheduler.  This never returns.  The machine
/// calls this from the trap path when an exception from user mode that is
/// not an interrupt ends the process, and [`end_if_killed`] calls it when
/// [`kill`] has marked the process to die.  The caller holds no lock and
/// nothing the process must release, since its stack is never unwound.
/// Interrupts are enabled here, whatever state the caller ran in, because
/// closing the files may sleep.
pub fn user_died(reason: DeathReason) -> ! {
    let pid = up().expect("user_died: no process to end");
    splx(IntrStatus::Enabled);
    close_files(pid);
    with_table(|table| die(table, pid, reason));
    sched();
    unreachable!("user_died: a dead process was scheduled again");
}

/// Take the file-descriptor group, the current directory, the name-space
/// group and the environment group out of the running process `pid`, in one
/// hold of the table lock, and drop them after releasing it.  A group's drop closes
/// its files, a Chan's drop closes its device, and a name-space group's
/// drop closes the Chans its mounts hold, and any of them may sleep, so
/// the process does this while it is still running, with interrupts
/// enabled, before [`die`] marks it.
///
/// They drop in that order, the descriptors first.  A process that serves files
/// holds its end of the connection as a descriptor: once that has closed, a
/// release of its current directory or of a mount in the tree it serves finds
/// the connection gone, where it would otherwise wait for an answer from the
/// process that is making it.
pub(super) fn close_files(pid: Pid) {
    let files = with_table(|table| {
        let idx = table.slot_of(pid).expect("close_files: process has no slot");
        let proc = &mut table.procs[idx];
        (proc.fdg.take(), proc.cwd.take(), proc.ns.take(), proc.env.take())
    });
    drop(files);
}

/// Mark the process `pid` dead with `reason`, in one hold of the table
/// lock: the slot keeps the reason, and the process's fate follows its
/// parent.  A process with a parent becomes a [`Zombie`](State::Zombie):
/// its slot stays in the table until the parent collects it with [`wait`],
/// and the scheduler frees its stack and address space after switching
/// away from it, as it does for a [`Dead`](State::Dead) process.  A
/// process with no parent becomes [`Dead`](State::Dead) and the scheduler
/// frees its slot at once.  Either way the process frees its reaped zombie
/// children, whose parents will not collect them, and gives its live
/// children to the table by making their parent 0, so they are freed when
/// they die.  [`close_files`] has already emptied the slot of its Chans, so
/// neither this nor the scheduler ever drops one.
pub(super) fn die(table: &mut Table, pid: Pid, reason: DeathReason) {
    let idx = table.slot_of(pid).expect("die: process has no slot");
    debug_assert!(
        table.procs[idx].fdg.is_none()
            && table.procs[idx].cwd.is_none()
            && table.procs[idx].ns.is_none()
            && table.procs[idx].env.is_none()
    );
    table.procs[idx].reason = reason;
    free_children(table, pid);
    let has_parent = table.procs[idx].parent != 0;
    table.procs[idx].state = if has_parent { State::Zombie } else { State::Dead };
}

/// Free the reaped zombie children of the process `pid` that is dying,
/// whose parents will not collect them, and give its live children to the
/// table by making their parent 0, so they are freed when they die.  A
/// zombie child the scheduler has not reaped yet keeps its slot, because
/// the process has not switched away from it and its slot is freed only
/// after that; its own reap finds its parent dead or gone and frees the
/// slot then.  Called in the one hold of the table lock in which `pid` is
/// marked dead.
fn free_children(table: &mut Table, pid: Pid) {
    let mut idx = 0;
    while idx < table.procs.len() {
        if table.procs[idx].parent == pid {
            if table.procs[idx].state == State::Zombie && table.procs[idx].stack.is_none() {
                table.procs[idx].pid = 0;
                table.procs[idx].parent = 0;
                table.procs[idx].reason = DeathReason::new();
                table.procs[idx].state = State::Free;
            } else {
                table.procs[idx].parent = 0;
            }
        }
        idx += 1;
    }
}

/// Mark the process `pid` to die at its next return to user mode, where
/// [`end_if_killed`] ends it.  A process in a system call runs the call to
/// its end first, and one asleep in a call is woken when its sleep can be
/// interrupted: the sleep fails, and the call with it.  A sleep that cannot be ends
/// with its own wakeup.  Success means the process is marked, not that it will end as
/// `killed`: one that exits or faults first ends with that reason.  Fails with
/// [`ERR_GONE`] when no live process is `pid`, and with
/// [`ERR_PERM`] for a kernel process, which never returns to user mode.
pub fn kill(pid: Pid) -> crate::Result<()> {
    with_table(|table| {
        let is_it = |proc: &Proc| proc.is_live() && proc.pid == pid;
        let idx = table.procs.iter().position(is_it).ok_or(ERR_GONE)?;
        if table.procs[idx].aspace.is_none() {
            return Err(ERR_PERM);
        }
        mark_to_die(table, idx);
        Ok(())
    })
}

/// Mark the process in the slot `idx` to die, and end its sleep.
pub(super) fn mark_to_die(table: &mut Table, idx: usize) {
    table.procs[idx].dying = true;
    crate::sleep::interrupt(table, idx);
}

/// Whether [`kill`] has marked the process running on this CPU to die.  False when
/// none runs.
fn is_dying() -> bool {
    up().is_some_and(|pid| {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("is_dying: unknown process");
            table.procs[idx].dying
        })
    })
}

/// Fail with [`ERR_INTERRUPTED`] when the running process has a reason not to stay
/// asleep, for a call that need not go on though nothing makes it sleep.  Does nothing
/// when no process runs.
pub fn check_interrupted() -> crate::Result<()> {
    let must_wake = up().is_some_and(|pid| {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("check_interrupted: unknown process");
            table.procs[idx].must_wake()
        })
    });
    if must_wake { Err(ERR_INTERRUPTED) } else { Ok(()) }
}

/// End the process running on this CPU with the reason `killed` when
/// [`kill`] has marked it to die, and do nothing otherwise.  Every return to
/// user mode calls this with interrupts masked, and keeps them masked until
/// user mode is entered, so no mark can be set between the check and the
/// entry.  The caller holds no lock, and nothing on its stack that must be
/// released, as [`user_died`] says.
pub fn end_if_killed() {
    if is_dying() {
        user_died(DeathReason::from_bytes(b"killed"));
    }
}

/// Wait for the process `pid` to die and return its [`DeathReason`], or
/// wait for any child of the caller when `pid` is 0 and return the pid
/// and reason of the child that died.  Each pass takes one hold of the
/// table lock: the hold collects a zombie child the scheduler has reaped
/// and that matches `pid`, and when there is none it checks whether the
/// caller has a child at all: a caller with none returns an error instead
/// of sleeping, and a caller with one puts itself to sleep on the rendez
/// in its own slot, so a child reaped after the hold finds the sleeper and
/// wakes it.  A caller that must not stay asleep fails with
/// [`ERR_INTERRUPTED`] instead of sleeping, having collected nobody.  A child
/// that died before the call is collected at once.  A
/// pid that is not a child of the caller is never collected, so waiting
/// for it waits while the caller has any other child.  Panics when called
/// with no process running.
pub fn wait(pid: Pid) -> crate::Result<(Pid, DeathReason)> {
    let me = up().expect("wait: no process to wait");
    loop {
        let outcome = with_table(|table| {
            if let Some(collected) = collect_zombie(table, me, pid) {
                return Outcome::Collected(collected);
            }
            if !has_child(table, me) {
                return Outcome::NoChildren;
            }
            let idx = table.slot_of(me).expect("wait: process has no slot");
            if table.procs[idx].must_wake() {
                return Outcome::Interrupted;
            }
            crate::sleep::sleep_process(table, me, crate::sleep::Wait::Interruptible, None);
            if table.procs[idx].wait_rendez.swap_sleeper(me) != 0 {
                panic!("wait: second sleeper");
            }
            Outcome::Asleep
        });
        match outcome {
            Outcome::Collected((child, reason)) => return Ok((child, reason)),
            Outcome::NoChildren => return Err("wait: no children"),
            Outcome::Interrupted => return Err(ERR_INTERRUPTED),
            Outcome::Asleep => sched(),
        }
    }
}

/// What one hold of the table lock in [`wait`] decided.
enum Outcome {
    /// A zombie child was collected: its pid and reason.
    Collected((Pid, DeathReason)),
    /// The caller has no child to wait for.
    NoChildren,
    /// The caller must not stay asleep.
    Interrupted,
    /// The caller went to sleep on its own [`wait_rendez`](Proc::wait_rendez).
    Asleep,
}

/// Whether the process `pid` has a child in the table, live or a zombie
/// the scheduler has not reaped yet: a process a child is waiting for.
/// Called in one hold of the table lock.
fn has_child(table: &Table, pid: Pid) -> bool {
    table.procs.iter().any(|proc| proc.parent == pid)
}

/// Free the slot of a zombie child of the process `me` that the scheduler
/// has reaped and that matches `pid`, or `None` when no such child is in
/// the table: `pid` 0 matches any child, and a zombie the scheduler has
/// not reaped yet is not collectible, because its process has not switched
/// away from its slot.  In one hold of the table lock, this clears the
/// slot for reuse.
pub(super) fn collect_zombie(table: &mut Table, me: Pid, pid: Pid) -> Option<(Pid, DeathReason)> {
    let mut idx = 0;
    while idx < table.procs.len() {
        let proc = &table.procs[idx];
        if proc.parent == me
            && proc.state == State::Zombie
            && proc.stack.is_none()
            && (pid == 0 || proc.pid == pid)
        {
            break;
        }
        idx += 1;
    }
    if idx == table.procs.len() {
        return None;
    }
    let proc = &mut table.procs[idx];
    let child = proc.pid;
    let reason = proc.reason;
    proc.pid = 0;
    proc.parent = 0;
    proc.reason = DeathReason::new();
    proc.state = State::Free;
    Some((child, reason))
}
