use super::*;

/// End the running process with `reason`: mark it dead or a zombie, and
/// switch to the scheduler.  This never returns.  The machine calls this
/// from the trap path when an exception from user mode that is not an
/// interrupt ends the process, and from the IRQ return path when [`kill`]
/// has marked the process to die.
pub fn user_died(reason: DeathReason) -> ! {
    let pid = up().expect("user_died: no process to end");
    let (fdg, cwd) = with_table(|table| die(table, pid, reason));
    drop(fdg);
    drop(cwd);
    sched();
    unreachable!("user_died: a dead process was scheduled again");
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
/// they die.  The process takes its file-descriptor group and its current
/// directory's Chan out of the slot and returns them, so its descriptors
/// close and its directory reference goes with it: the caller drops them
/// after releasing the table lock, because a group's drop closes the files
/// and a Chan's drop closes its device, and either may sleep.
pub(super) fn die(
    table: &mut Table,
    pid: Pid,
    reason: DeathReason,
) -> (Option<Arc<FdGroup>>, Option<Arc<Chan>>) {
    let idx = table.slot_of(pid).expect("die: process has no slot");
    table.procs[idx].reason = reason;
    let fdg = table.procs[idx].fdg.take();
    let cwd = table.procs[idx].cwd.take();
    free_children(table, pid);
    let has_parent = table.procs[idx].parent != 0;
    table.procs[idx].state = if has_parent { State::Zombie } else { State::Dead };
    (fdg, cwd)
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

/// Mark the process `pid` to die at its next return to user mode: the
/// machine's trap path checks the mark on the way back from an interrupt
/// taken from user mode, and the scheduler checks it when it picks the
/// process, ending a marked process with a short reason instead of running
/// it.  A process that is already dead keeps no mark; a process that never
/// returns to user mode keeps the mark with no effect.
pub fn kill(pid: Pid) {
    with_table(|table| {
        let Some(idx) = table.slot_of(pid) else {
            return;
        };
        let proc = &mut table.procs[idx];
        if !matches!(proc.state, State::Dead | State::Zombie) {
            proc.dying = true;
        }
    });
}

/// Whether the process running on this CPU is marked to die at its next
/// return to user mode, or no process runs: the machine's trap path checks
/// this on the way back from an interrupt taken from user mode, and the
/// scheduler checks it when it picks the process, ending a marked process
/// with a short reason instead of running it.
pub fn dying() -> bool {
    let Some(pid) = up() else {
        return false;
    };
    with_table(|table| {
        let idx = table.slot_of(pid).expect("dying: unknown process");
        table.procs[idx].dying
    })
}

/// Wait for the process `pid` to die and return its [`DeathReason`], or
/// wait for any child of the caller when `pid` is 0 and return the pid
/// and reason of the child that died.  Each pass takes one hold of the
/// table lock: the hold collects a zombie child the scheduler has reaped
/// and that matches `pid`, and when there is none it checks whether the
/// caller has a child at all: a caller with none returns an error instead
/// of sleeping, and a caller with one puts itself to sleep on the rendez
/// in its own slot, so a child reaped after the hold finds the sleeper and
/// wakes it.  A child that died before the call is collected at once.  A
/// pid that is not a child of the caller is never collected, so waiting
/// for it waits while the caller has any other child.  Panics when called
/// with no process running.
pub fn wait(pid: Pid) -> crate::Result<(Pid, DeathReason)> {
    let me = up().expect("wait: no process to wait");
    loop {
        let outcome = with_table(|table| {
            if let Some(collected) = collect_zombie(table, me, pid) {
                return Wait::Collected(collected);
            }
            if !has_child(table, me) {
                return Wait::NoChildren;
            }
            crate::sleep::sleep_process(table, me);
            let idx = table.slot_of(me).expect("wait: process has no slot");
            if table.procs[idx].wait_rendez.swap_sleeper(me) != 0 {
                panic!("wait: second sleeper");
            }
            Wait::Asleep
        });
        match outcome {
            Wait::Collected((child, reason)) => return Ok((child, reason)),
            Wait::NoChildren => return Err("wait: no children"),
            Wait::Asleep => sched(),
        }
    }
}

/// What one hold of the table lock in [`wait`] decided.
enum Wait {
    /// A zombie child was collected: its pid and reason.
    Collected((Pid, DeathReason)),
    /// The caller has no child to wait for.
    NoChildren,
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
