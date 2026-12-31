use super::*;
use crate::arch::{IntrStatus, splx};
use crate::dev::{ERR_INTERRUPTED, ERR_PERM};

/// End the running process with `reason`, and all others that have its memory, as something there
/// may be half changed.  The machine
/// calls this from the trap path when an exception from user mode that is
/// not an interrupt ends the process, and [`note::before_user`] calls it when
/// the process is marked to die or a note ends it.  All else is as for [`user_exited`].
pub fn user_died(reason: DeathReason) -> ! {
    let pid = up().expect("user_died: no process to end");
    let reason = begin_end(pid, reason, true);
    end_running(pid, reason)
}

/// End the running process, and no other, with `reason`, or with that of the others' end if it is
/// marked with one: close its files, mark it dead,
/// and switch to the scheduler.  This never returns.  The caller holds no
/// lock and nothing the process must release, since its stack is never unwound.
/// Interrupts are enabled here, whatever state the caller ran in, because closing
/// the files may sleep.  Its notes go first, so none ends such a sleep.
pub fn user_exited(reason: DeathReason) -> ! {
    let pid = up().expect("user_exited: no process to end");
    let reason = begin_end(pid, reason, false);
    end_running(pid, reason)
}

/// Do what is left of the end of the running process `pid`, as [`user_exited`] says.
fn end_running(pid: Pid, reason: DeathReason) -> ! {
    splx(IntrStatus::Enabled);
    close_files(pid);
    with_table(|table| die(table, pid, reason));
    sched();
    unreachable!("user_exited: a dead process was scheduled again");
}

/// The reason that the process `pid` ends with, which wants to end with `reason`: that of its mark
/// if it has one, so that all have the same, and the first is not hidden by what comes of it.
/// Without one all others that have its memory are marked too if `is_for_all`.  None can join after
/// this, since a process that is marked starts none.
fn begin_end(pid: Pid, reason: DeathReason, is_for_all: bool) -> DeathReason {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("begin_end: process has no slot");
        if table.procs[idx].dying {
            return table.procs[idx].reason;
        }
        if is_for_all {
            mark_neighbours(table, idx, reason);
        }
        reason
    })
}

/// Mark all to die with `reason` that have the memory of the process in the slot `idx`, but for
/// itself and those that are only [kept](Membership::Kept) or have left.
fn mark_neighbours(table: &mut Table, idx: usize, reason: DeathReason) {
    for other in 0..NPROC {
        if other != idx && table.is_member_beside(other, idx, Membership::Full) {
            mark_to_die(table, other, reason);
        }
    }
}

/// End the running process with `reason` as [`user_died`] does, for a fault in user mode whose
/// trap frame the machine's handle `frame` names, and leave a [record](crash) of it.  Its
/// parent finds the record once it has collected the process.  The process may be
/// [kept](broken) with its memory, which others that had it may still change until they have
/// ended.  Of several that fault at once in one memory the first is kept.
pub fn user_faulted(reason: DeathReason, frame: usize) -> ! {
    splx(IntrStatus::Enabled);
    crash::record(reason, crate::arch::user_links(frame));
    let pid = up().expect("user_faulted: no process to end");
    let reason = begin_end(pid, reason, true);
    space::keep_memory(pid);
    give_up_files(pid);
    if with_table(|table| broken::keep(table, pid, reason)) {
        sched();
        unreachable!("user_faulted: a broken process was scheduled again");
    }
    end_running(pid, reason)
}

/// Have the process `pid`, which is ending, unmap its own [stack](stacks) if it had joined and is
/// not [marked](mark_to_die), as then the whole memory goes,
/// [leave](space::leave) its space, and then [close](give_up_files) its files, since a close may
/// wait.
pub(super) fn close_files(pid: Pid) {
    let own = with_table(|table| {
        let idx = table.slot_of(pid).expect("close_files: process has no slot");
        let proc = &mut table.procs[idx];
        proc.thread_stack.take().filter(|_| !proc.dying).zip(proc.space.clone())
    });
    if let Some((stack, space)) = own {
        stacks::unmap(&space, stack);
    }
    space::leave(pid);
    give_up_files(pid);
}

/// Take the notes, the file-descriptor group, the file of the program, the current
/// directory, the name-space group and the environment group out of the running process
/// `pid`, in one hold of the table lock, and drop them after releasing it.  A group's drop
/// closes its files, a Chan's drop closes its device, and a name-space group's drop
/// closes the Chans its mounts hold, and any of them may sleep, so the process does
/// this while it is still running, with interrupts enabled, before [`die`] marks it.
///
/// They drop in that order, the descriptors first.  A process that serves files
/// holds its end of the connection as a descriptor: once that has closed, a
/// release of its program's file, of its current directory or of a mount in the tree it
/// serves finds the connection gone, where it would otherwise wait for an answer from the
/// process that is making it.
fn give_up_files(pid: Pid) {
    let (notes, files) = with_table(|table| {
        let idx = table.slot_of(pid).expect("close_files: process has no slot");
        let proc = &mut table.procs[idx];
        let files =
            (proc.fdg.take(), proc.file.take(), proc.cwd.take(), proc.ns.take(), proc.env.take());
        (proc.notes.take(), files)
    });
    drop(notes);
    drop(files);
}

/// Mark the process `pid` [`Dead`](State::Dead) with `reason`, in one hold of the table
/// lock.  The slot keeps the reason, and the scheduler does the rest after switching away
/// from the process, as the state says.  The process frees its zombie children, which nobody
/// will collect, and gives its other children to the table by making their parent 0, so they
/// are freed when they die.  [`close_files`] has already emptied the slot of its Chans, so
/// neither this nor the scheduler ever drops one.
pub(super) fn die(table: &mut Table, pid: Pid, reason: DeathReason) {
    let idx = table.slot_of(pid).expect("die: process has no slot");
    debug_assert!(
        table.procs[idx].fdg.is_none()
            && table.procs[idx].file.is_none()
            && table.procs[idx].cwd.is_none()
            && table.procs[idx].ns.is_none()
            && table.procs[idx].env.is_none()
            && table.procs[idx].notes.is_none()
            && (table.procs[idx].space.is_none()
                || table.procs[idx].membership == Membership::Left)
    );
    table.procs[idx].reason = reason;
    stop::tell(table, idx, Err(ERR_GONE));
    free_children(table, pid);
    table.procs[idx].state = State::Dead;
}

/// Free the zombie children of the process `pid` that is dying, which nobody will collect, and
/// give its others to the table by making their parent 0, so they are freed when they die.  A
/// child that is [`Dead`](State::Dead) keeps its slot, because a scheduler still gives back
/// what it had, and frees the slot then.  Called in the one hold of the table lock in which
/// `pid` is marked dead.
pub(super) fn free_children(table: &mut Table, pid: Pid) {
    for child in table.procs.iter_mut().filter(|proc| proc.parent == pid) {
        if child.state == State::Zombie {
            child.vacate();
        } else {
            child.parent = 0;
        }
    }
}

/// Mark the process `pid`, and all that have its memory, to die at the next return to user mode,
/// where [`note::before_user`] ends them.  A process in a system call runs the call to
/// its end first, and one asleep in a call is woken when its sleep can be
/// interrupted: the sleep fails, and the call with it.  A sleep that cannot be ends
/// with its own wakeup.  One that is [`Stopped`](State::Stopped)
/// goes on, to end, and one that is [kept after a fault](broken) is freed before this returns, unless its CPU
/// has not let go of it yet or another process is ending it.
/// Success means the process is marked, not that it will end as
/// `killed`: one that had begun to end has the reason of that, and when it was to end alone the others go on.  Fails with
/// [`ERR_GONE`] when no live process is `pid`, and with
/// [`ERR_PERM`] for a kernel process, which never returns to user mode.
pub fn kill(pid: Pid) -> crate::Result<()> {
    let ending = with_table(|table| {
        let is_it = |proc: &Proc| proc.is_live() && proc.pid == pid;
        let idx = table.procs.iter().position(is_it).ok_or(ERR_GONE)?;
        if table.procs[idx].space.is_none() {
            return Err(ERR_PERM);
        }
        if table.procs[idx].state == State::Broken {
            return Ok(broken::end(table, idx));
        }
        let reason = DeathReason::from_bytes(b"killed");
        if !table.procs[idx].dying && table.procs[idx].membership == Membership::Full {
            mark_neighbours(table, idx, reason);
        }
        mark_to_die(table, idx, reason);
        Ok(None)
    })?;
    if let Some(ending) = ending {
        broken::free(ending);
    }
    Ok(())
}

/// Mark the process in the slot `idx` to die with `reason`, unless it is marked with another, and
/// end its sleep or its stop.  Another CPU that runs it is interrupted, so that it ends now and not
/// at the next tick.
pub(super) fn mark_to_die(table: &mut Table, idx: usize, reason: DeathReason) {
    let proc = &mut table.procs[idx];
    if !proc.dying {
        (proc.dying, proc.reason) = (true, reason);
    }
    if let Some(cpu) = proc.cpu.filter(|&cpu| cpu != mach().cpu) {
        crate::arch::interrupt_cpu(cpu);
    }
    if table.procs[idx].state == State::Stopped {
        table.make_ready(idx);
    }
    crate::sleep::interrupt(table, idx);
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

/// Wait for the process `pid` to die and return its [`DeathReason`], or
/// wait for any child of the caller when `pid` is 0 and return the pid
/// and reason of the child that died.  Each pass takes one hold of the
/// table lock: the hold collects a zombie child that matches `pid`, and when
/// there is none it checks whether the caller has a child at all: a caller
/// with none returns an error instead of sleeping, and a caller with one puts
/// itself to sleep on the rendez in its own slot, so a child that becomes a
/// zombie after the hold finds the sleeper and wakes it.  A caller that must
/// not stay asleep fails with [`ERR_INTERRUPTED`] instead of sleeping, having
/// collected nobody.  A child that is a zombie before the call is collected at
/// once, and so is one that is [kept after a fault](broken), which stays without a parent.  A
/// pid that is not a child of the caller is never collected, so
/// waiting for it waits while the caller has any other child.  Panics when
/// called with no process running.
pub fn wait(pid: Pid) -> crate::Result<(Pid, DeathReason)> {
    wait_ended(pid).map(|ended| (ended.pid, ended.reason))
}

/// A child that was collected, and the time that it and the children it waited for took.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ended {
    pub pid: Pid,
    pub reason: DeathReason,
    pub spent: Spent,
}

/// [`wait`], with the time the child took, which from now on counts as that of the caller's
/// children.
pub fn wait_ended(pid: Pid) -> crate::Result<Ended> {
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
            Outcome::Collected(ended) => return Ok(ended),
            Outcome::NoChildren => return Err("wait: no children"),
            Outcome::Interrupted => return Err(ERR_INTERRUPTED),
            Outcome::Asleep => sched(),
        }
    }
}

/// What one hold of the table lock in [`wait`] decided.
enum Outcome {
    /// A zombie child was collected.
    Collected(Ended),
    /// The caller has no child to wait for.
    NoChildren,
    /// The caller must not stay asleep.
    Interrupted,
    /// The caller went to sleep on its own [`wait_rendez`](Proc::wait_rendez).
    Asleep,
}

/// Whether the process `pid` has a child in the table, live, a zombie, or
/// [`Dead`](State::Dead), which will be a zombie.  Called in one hold of the table lock.
fn has_child(table: &Table, pid: Pid) -> bool {
    table.procs.iter().any(|proc| proc.parent == pid)
}

/// Free the slot of a child of the process `me` that has ended and matches `pid`, or leave it
/// there without a parent when it is [kept](broken), add its times to those
/// of the children of `me`, and return what is told of it, or `None` when no such child is in the
/// table: `pid` 0 matches any child.
/// Called in one hold of the table lock.
pub(super) fn collect_zombie(table: &mut Table, me: Pid, pid: Pid) -> Option<Ended> {
    let is_it = |proc: &&mut Proc| {
        let has_ended = match proc.state {
            State::Zombie => true,
            State::Broken => proc.cpu.is_none(),
            _ => false,
        };
        has_ended && proc.parent == me && (pid == 0 || proc.pid == pid)
    };
    let child = table.procs.iter_mut().find(is_it)?;
    let ended = Ended { pid: child.pid, reason: child.reason, spent: child.times.total() };
    if child.state == State::Zombie {
        child.vacate();
    } else {
        child.parent = 0;
    }
    if let Some(parent) = table.slot_of(me) {
        table.procs[parent].times.add_child(ended.spent);
    }
    Some(ended)
}
