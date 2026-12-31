use super::exit::{close_files, collect_zombie, die};
use super::sched::after_switch;
use super::*;
use crate::mach::MAX_CPUS;
use core::sync::atomic::AtomicUsize;

pub(crate) mod broken;
mod ends;
pub(crate) mod load;
mod smp;
mod space;
mod stops;
mod text;
mod threads;
mod times;
mod user;
mod words;
mod write;

fn noop(_arg: usize) {}

/// The process that each CPU's scheduler picked last and has not seen switch back.
static PICKED: [AtomicUsize; MAX_CPUS] = [const { AtomicUsize::new(NO_PROCESS) }; MAX_CPUS];

/// Forget what each CPU picked, for a new table.
pub(super) fn forget_picks() {
    PICKED.iter().for_each(|picked| picked.store(NO_PROCESS, Ordering::Relaxed));
}

/// Do what this CPU's scheduler does when the process that it picked last has switched away,
/// which the test's switch leaves out.
fn switch_back() {
    let picked = &PICKED[crate::arch::cpu_id()];
    let pid = picked.load(Ordering::Relaxed);
    if up().is_none() && pid != NO_PROCESS {
        picked.store(NO_PROCESS, Ordering::Relaxed);
        after_switch(pid, crate::arch::splhi());
    }
}

/// Go on as this CPU's scheduler until it has picked a process, and give that.
fn pick_next() -> Option<Pid> {
    switch_back();
    let pid = sched::pick_next()?.pid;
    PICKED[crate::arch::cpu_id()].store(pid, Ordering::Relaxed);
    Some(pid)
}

/// Do what a scheduler does with the process `pid`, which has died and switched away: give back
/// what it had and announce its end.
fn reap(pid: Pid) {
    after_switch(pid, crate::arch::splhi());
}

/// Have the live process `pid` run, whatever it did before.
pub(crate) fn set_running(pid: Pid) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("it lives");
        table.procs[idx].state = State::Running;
    });
    mach().current.store(pid, Ordering::Relaxed);
    current_aspace().map_or_else(crate::arch::aspace_kernel, crate::arch::aspace_switch);
}

/// Take the oldest process off the run queue.
pub(crate) fn pop_ready() -> Option<Pid> {
    with_table(|table| table.runq.pop(0)).map(|(pid, _)| pid)
}

/// `kproc` gives each process a new pid, a free slot in the ready state
/// and the name it was given.
#[test]
fn kproc_allocates_slots_and_names() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    let b = kproc("b", noop, 0);
    assert_eq!(a, 1);
    assert_eq!(b, 2);

    TABLE.with(|table| {
        assert_eq!(table.runq.len(), 2);
        for (idx, proc) in table.procs.iter().enumerate() {
            match proc.pid {
                0 => assert_eq!(proc.state, State::Free),
                pid if pid == a || pid == b => {
                    assert_eq!(proc.state, State::Ready);
                    assert_eq!(idx, if pid == a { 0 } else { 1 });
                }
                other => panic!("unexpected pid {other}"),
            }
        }
        assert_eq!(&table.procs[0].name[..1], b"a");
        assert_eq!(&table.procs[1].name[..1], b"b");
    });

    reset_for_test();
}

/// A name longer than [`NAME_LEN`] is truncated, not rejected.
#[test]
fn kproc_truncates_long_names() {
    let _guard = lock_for_test();
    reset_for_test();

    let long = "x".repeat(NAME_LEN + 10);
    let pid = kproc(&long, noop, 0);
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert_eq!(&table.procs[idx].name[..], &long.as_bytes()[..NAME_LEN]);
    });

    reset_for_test();
}

/// The table holds [`NPROC`] processes; the next `kproc` panics.
#[test]
#[should_panic(expected = "kproc: out of processes")]
fn kproc_panics_when_the_table_is_full() {
    let _guard = lock_for_test();
    reset_for_test();

    for _ in 0..NPROC {
        kproc("p", noop, 0);
    }
    kproc("overflow", noop, 0);
}

/// The run queue hands processes out oldest first, and the pick marks
/// the process running and current.
#[test]
fn run_queue_is_fifo() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    let b = kproc("b", noop, 0);
    let c = kproc("c", noop, 0);

    assert_eq!(pick_next(), Some(a));
    assert_eq!(pick_next(), Some(b));
    assert_eq!(pick_next(), Some(c));
    assert_eq!(pick_next(), None);
    assert_eq!(up(), Some(c));

    TABLE.with(|table| {
        assert_eq!(table.runq.len(), 0);
        assert_eq!(table.procs[0].state, State::Running);
    });

    reset_for_test();
}

/// `yield_now` puts the caller back on the run queue behind the
/// processes already there.  The test build's context switch does
/// nothing, so the caller simply carries on after yielding.
#[test]
fn yield_now_requeues_the_caller() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    let b = kproc("b", noop, 0);

    assert_eq!(pick_next(), Some(a));
    yield_now();
    assert_eq!(pick_next(), Some(b));
    yield_now();
    assert_eq!(pick_next(), Some(a));
    assert_eq!(pick_next(), Some(b));
    assert_eq!(pick_next(), None);

    reset_for_test();
}

/// A process running when the reschedule is marked due is requeued
/// ready, behind whatever is already queued, and switched to the
/// scheduler.  The test build's switch does nothing, so the caller
/// carries on after the check.
#[test]
fn preempt_requeues_a_running_process() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    let b = kproc("b", noop, 0);
    assert_eq!(pick_next(), Some(a));
    mach().preempt_due.store(true, Ordering::Relaxed);

    preempt_check();

    assert_eq!(up(), None);
    switch_back();
    with_table(|table| {
        let idx = table.slot_of(a).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Ready);
        assert_eq!(table.runq.len(), 2);
    });
    assert_eq!(pick_next(), Some(b));
    assert_eq!(pick_next(), Some(a));
    assert_eq!(pick_next(), None);

    reset_for_test();
}

/// A process that has marked itself asleep but has not yet switched
/// is not requeued by preemption, and the check does not switch it
/// out: the process keeps running to its own `sched`, and its wakeup
/// makes it ready.
#[test]
fn preempt_does_not_requeue_a_sleeping_process() {
    let _guard = lock_for_test();
    reset_for_test();

    let pid = kproc("sleeper", noop, 0);
    assert_eq!(pick_next(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        table.procs[idx].state = State::Sleeping;
    });
    mach().preempt_due.store(true, Ordering::Relaxed);

    preempt_check();

    assert_eq!(up(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Sleeping);
        assert_eq!(table.runq.len(), 0);
    });

    reset_for_test();
}

/// A process the check left to switch out on its own is woken and
/// picked again, and a later tick preempts it once: it is requeued and
/// switched out exactly once, never left running and off the run
/// queue, so it is not lost.
#[test]
fn a_sleeping_process_switches_out_once_after_being_woken() {
    let _guard = lock_for_test();
    reset_for_test();

    let pid = kproc("sleeper", noop, 0);
    assert_eq!(pick_next(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        table.procs[idx].state = State::Sleeping;
    });
    mach().preempt_due.store(true, Ordering::Relaxed);

    preempt_check();

    assert_eq!(up(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Sleeping);
        assert_eq!(table.runq.len(), 0);
    });

    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        table.make_ready(idx);
    });
    sched();
    assert_eq!(pick_next(), Some(pid));
    assert_eq!(up(), Some(pid));

    mach().preempt_due.store(true, Ordering::Relaxed);
    preempt_check();

    assert_eq!(up(), None);
    switch_back();
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Ready);
        assert_eq!(table.runq.len(), 1);
    });
    assert_eq!(pick_next(), Some(pid));
    assert_eq!(pick_next(), None);

    reset_for_test();
}

/// A process already made ready by a wakeup in the window between
/// marking itself asleep and switching is not queued twice: the check
/// neither requeues nor switches it, leaving it to switch out on its own,
/// and it is on the run queue once after that.
#[test]
fn preempt_does_not_queue_a_ready_process_twice() {
    let _guard = lock_for_test();
    reset_for_test();

    let pid = kproc("woken", noop, 0);
    assert_eq!(pick_next(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        table.make_ready(idx);
    });
    mach().preempt_due.store(true, Ordering::Relaxed);

    preempt_check();

    assert_eq!(up(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Ready);
        assert_eq!(table.runq.len(), 0, "it is still on this CPU");
    });
    sched();
    assert_eq!(pick_next(), Some(pid));
    assert_eq!(pick_next(), None);

    reset_for_test();
}

/// With no process running the scheduler's own context is not
/// preempted, and with no reschedule marked due a running process is
/// left alone: the check does nothing in either case.
#[test]
fn preempt_does_nothing_without_a_process_or_a_mark() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    mach().preempt_due.store(true, Ordering::Relaxed);
    preempt_check();
    TABLE.with(|table| {
        let idx = table.slot_of(a).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Ready);
        assert_eq!(table.runq.len(), 1);
    });

    assert_eq!(pick_next(), Some(a));
    preempt_check();
    TABLE.with(|table| {
        let idx = table.slot_of(a).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Running);
        assert_eq!(table.runq.len(), 0);
    });

    reset_for_test();
}

/// A process switching to the scheduler leaves this CPU with no current
/// process: on the scheduler side [`up`] reports `None` until the
/// scheduler picks the next process.
#[test]
fn sched_clears_the_current_process() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    assert_eq!(pick_next(), Some(a));
    assert_eq!(up(), Some(a));

    sched();
    assert_eq!(up(), None);

    reset_for_test();
}

/// A process that exits becomes dead, the scheduler takes its stack and frees its
/// slot, and the next `kproc` reuses the slot.
#[test]
fn slot_is_reused_after_exit() {
    let _guard = lock_for_test();
    reset_for_test();

    let a = kproc("a", noop, 0);
    assert_eq!(pick_next(), Some(a));

    with_table(|table| die(table, a, DeathReason::new()));
    reap(a);

    TABLE.with(|table| {
        assert_eq!(table.procs[0].stack, None);
        assert_eq!(table.procs[0].state, State::Free);
        assert_eq!(table.procs[0].pid, 0);
    });

    let b = kproc("b", noop, 0);
    assert_ne!(b, a);
    TABLE.with(|table| {
        assert_eq!(table.procs[0].pid, b);
        assert_eq!(table.procs[0].state, State::Ready);
    });

    reset_for_test();
}

/// A parent that waits collects a zombie child that died before the
/// call: `wait` frees the child's slot and returns the child's pid and
/// the reason it held.
#[test]
fn wait_collects_a_zombie_child() {
    let _guard = lock_for_test();
    reset_for_test();

    let parent = kproc("parent", noop, 0);
    assert_eq!(pick_next(), Some(parent));
    let child = kproc("child", noop, 0);
    assert_eq!(child, 2);

    with_table(|table| die(table, child, DeathReason::from_bytes(b"child reason")));
    reap(child);

    with_table(|table| {
        let idx = table.slot_of(child).expect("zombie child has a slot");
        assert_eq!(table.procs[idx].state, State::Zombie);
    });

    assert_eq!(wait(child), Ok((child, DeathReason::from_bytes(b"child reason"))));

    with_table(|table| {
        assert!(table.slot_of(child).is_none());
        let idx = table.slot_of(parent).expect("parent has a slot");
        assert_eq!(table.procs[idx].state, State::Running);
    });

    reset_for_test();
}

/// A parent that waits for a child that has not died yet sleeps on the
/// rendez in its own slot, and the reap of the child wakes it: the test
/// drives the hold of [`wait`] stepwise, because the test build's switch
/// does nothing and a `wait` with no zombie would loop forever.
#[test]
fn wait_sleeps_until_a_child_is_reaped() {
    let _guard = lock_for_test();
    reset_for_test();

    let parent = kproc("parent", noop, 0);
    assert_eq!(pick_next(), Some(parent));
    let child = kproc("child", noop, 0);

    let slept = with_table(|table| {
        assert!(collect_zombie(table, parent, 0).is_none());
        crate::sleep::sleep_process(table, parent, crate::sleep::Wait::Interruptible, None);
        let idx = table.slot_of(parent).expect("parent has a slot");
        table.procs[idx].wait_rendez.swap_sleeper(parent) == 0
    });
    assert!(slept);
    with_table(|table| {
        let idx = table.slot_of(parent).expect("parent has a slot");
        assert_eq!(table.procs[idx].state, State::Sleeping);
        assert!(table.procs[idx].wait_rendez.is_sleeping());
    });

    with_table(|table| die(table, child, DeathReason::new()));
    reap(child);

    with_table(|table| {
        let idx = table.slot_of(parent).expect("parent has a slot");
        assert_eq!(table.procs[idx].state, State::Ready);
        assert!(!table.procs[idx].wait_rendez.is_sleeping());
    });

    assert_eq!(wait(0), Ok((child, DeathReason::new())));

    reset_for_test();
}

/// A process that waits with no children gets an error value instead
/// of sleeping forever, whether it waits for any child or for a pid
/// that is not its own.
#[test]
fn wait_with_no_children_returns_an_error() {
    let _guard = lock_for_test();
    reset_for_test();

    let solo = kproc("solo", noop, 0);
    assert_eq!(pick_next(), Some(solo));

    assert_eq!(wait(0), Err("wait: no children"));
    assert_eq!(wait(solo), Err("wait: no children"));

    reset_for_test();
}

/// A child whose parent died is given to the table with parent 0, and
/// when it dies its slot is freed at once: no one is left to collect a
/// zombie, so it never becomes one.
#[test]
fn an_orphan_child_is_freed_at_once_when_it_dies() {
    let _guard = lock_for_test();
    reset_for_test();

    let parent = kproc("parent", noop, 0);
    assert_eq!(pick_next(), Some(parent));
    let child = kproc("child", noop, 0);

    with_table(|table| die(table, parent, DeathReason::new()));
    reap(parent);

    with_table(|table| {
        let idx = table.slot_of(child).expect("child has a slot");
        assert_eq!(table.procs[idx].parent, 0);
    });

    with_table(|table| die(table, child, DeathReason::new()));
    with_table(|table| {
        let idx = table.slot_of(child).expect("child has a slot");
        assert_eq!(table.procs[idx].state, State::Dead);
    });
    reap(child);

    with_table(|table| {
        assert!(table.slot_of(child).is_none());
    });

    reset_for_test();
}

/// A parent that dies frees a zombie child it has left behind: the
/// child's slot was reaped and waits for a parent that will never
/// collect it, so the parent's death frees the slot instead.  A child
/// the scheduler has not reaped yet keeps its slot until its own reap
/// finds its parent gone.
#[test]
fn a_dying_parent_frees_its_zombie_children() {
    let _guard = lock_for_test();
    reset_for_test();

    let parent = kproc("parent", noop, 0);
    assert_eq!(pick_next(), Some(parent));
    let reaped = kproc("reaped", noop, 0);
    let un_reaped = kproc("unreaped", noop, 0);

    with_table(|table| die(table, reaped, DeathReason::new()));
    reap(reaped);
    with_table(|table| {
        let idx = table.slot_of(reaped).expect("zombie child has a slot");
        assert_eq!(table.procs[idx].state, State::Zombie);
    });

    with_table(|table| die(table, un_reaped, DeathReason::new()));
    with_table(|table| die(table, parent, DeathReason::new()));

    with_table(|table| {
        assert!(table.slot_of(reaped).is_none());
        let idx = table.slot_of(un_reaped).expect("un-reaped child has a slot");
        assert_eq!(table.procs[idx].state, State::Dead);
        assert_eq!(table.procs[idx].parent, 0);
    });

    reap(un_reaped);
    with_table(|table| {
        assert!(table.slot_of(un_reaped).is_none());
    });

    reset_for_test();
}

/// A process marked to die is picked and run like any other, so it reaches
/// the end of the system call it was switched out in: the scheduler neither
/// ends it nor frees its slot.
#[test]
fn a_killed_process_is_still_picked() {
    let _guard = lock_for_test();
    reset_for_test();

    let aspace = crate::arch::aspace_make().expect("a space");
    let pid = uproc("marked", aspace, Segments::new(), 0, 0, None);
    assert_eq!(kill(pid), Ok(()));

    assert_eq!(pick_next(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert_eq!(table.procs[idx].state, State::Running);
        assert!(table.procs[idx].dying);
    });

    reset_for_test();
}

/// A process that ends closes its files while it is still running: once
/// `close_files` returns, the device's closes have run, the slot holds no
/// Chan, no name-space group and no environment group, and the process is not yet marked dead.
#[test]
fn files_close_before_the_process_is_marked_dead() {
    let _guard = lock_for_test();
    reset_for_test();

    let counted = |path| {
        let qid = crate::chan::Qid { path, version: 0, ty: 0 };
        Chan::new_open(crate::dev::COUNTING, qid, b"counted", 0).expect("there is memory")
    };
    let ns = Arc::new(crate::namespace::Nspace::new());
    ns.bind(&counted(5), &counted(6), crate::syscall::MREPL).expect("the bind takes");
    let pid = kproc("files", noop, 0);
    assert_eq!(pick_next(), Some(pid));
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        let fdg = FdGroup::with_std(counted(1), counted(2), counted(3));
        table.procs[idx].fdg = Some(Arc::new(fdg));
        table.procs[idx].cwd = Some(counted(4));
        table.procs[idx].ns = Some(ns);
        table.procs[idx].env = Some(EnvGroup::new().expect("a group"));
    });

    let before = crate::chan::tests::closes();
    close_files(pid);

    assert_eq!(crate::chan::tests::closes(), before + 5);
    with_table(|table| {
        let idx = table.slot_of(pid).expect("process has a slot");
        assert!(table.procs[idx].fdg.is_none() && table.procs[idx].cwd.is_none());
        assert!(table.procs[idx].ns.is_none() && table.procs[idx].env.is_none());
        assert_eq!(table.procs[idx].state, State::Running);
    });

    reset_for_test();
}

/// Discarding the address space of a failed call loads the running
/// process's own again, and for a kernel process loads none.
#[test]
fn discarding_an_aspace_loads_the_callers_own() {
    let _guard = lock_for_test();
    reset_for_test();

    let own = crate::arch::aspace_make().expect("a space");
    let kernel = kproc("kernel", noop, 0);
    let user = uproc("user", own, Segments::new(), 0, 0, None);

    assert_eq!(pick_next(), Some(kernel));
    discard_aspace(crate::arch::aspace_make().expect("a space"));
    assert_eq!(crate::arch::test_loaded_aspace(), None);

    assert_eq!(pick_next(), Some(user));
    discard_aspace(crate::arch::aspace_make().expect("a space"));
    assert_eq!(crate::arch::test_loaded_aspace(), Some(own));

    reset_for_test();
}

/// An `rfork` that finds the table full drops the name-space group it made
/// with no lock held.  The parent's group is replaced under the copy by
/// another process, at each point where one could cut in, so that the copy
/// may hold the last reference to the Chan in it.
#[test]
fn a_failed_rfork_drops_its_name_space_after_the_hold() {
    use crate::arch::preempt_after;
    use crate::chan::{Chan, Qid, tests};

    let _guard = lock_for_test();
    let chan = |dev, path| {
        Chan::new_open(dev, Qid { path, version: 0, ty: 0 }, b"file", 0).expect("there is memory")
    };
    let mut held_by_the_copy = 0;
    for after in 0.. {
        reset_for_test();
        let aspace = crate::arch::aspace_make().expect("a space");
        let parent = uproc("parent", aspace, Segments::new(), 0, 0, None);
        while with_table(|table| table.free_slot().is_some()) {
            kproc("filler", noop, 0);
        }
        assert_eq!(pick_next(), Some(parent));
        let place = chan(crate::dev::ROOT, 100);
        let ns = current_ns();
        ns.bind(&chan(crate::dev::COUNTING, 1), &place, 0).expect("the bind takes");

        let (before, masked) = (tests::closes(), tests::masked_closes());
        let closed = Arc::new(core::sync::atomic::AtomicBool::new(false));
        let other_closed = Arc::clone(&closed);
        let other = move || {
            ns.bind(&chan(crate::dev::ROOT, 2), &place, 0).expect("the bind takes");
            other_closed.store(tests::closes() == before + 1, Ordering::Relaxed);
        };
        let (result, cut_in) = preempt_after(after, other, || rfork(RFPROC | RFNAMEG, 1));
        assert_eq!(result, Err("rfork: out of processes"));
        assert_eq!(tests::closes(), before + 1);
        assert_eq!(tests::masked_closes(), masked);
        if !cut_in {
            break;
        }
        held_by_the_copy += !closed.load(Ordering::Relaxed) as usize;
    }
    assert!(held_by_the_copy > 0);
    reset_for_test();
}

/// A process without a name-space group has nothing to look a path up in,
/// which is a kernel bug and not an error for the caller.
#[test]
#[should_panic(expected = "process has no name-space group")]
fn a_process_needs_a_name_space() {
    let _guard = lock_for_test();
    reset_for_test();
    let pid = kproc("kernel", noop, 0);
    assert_eq!(pick_next(), Some(pid));
    current_ns();
}

/// A child shares its parent's environment group, takes a copy of it with
/// `RFENVG`, or an empty one with `RFCENVG`.  A child that ends, and an `rfork`
/// that finds the table full, leave no reference to a group behind.
#[test]
fn rfork_shares_copies_or_empties_the_environment() {
    let _guard = lock_for_test();
    reset_for_test();
    let aspace = crate::arch::aspace_make().expect("a space");
    let parent = uproc("parent", aspace, Segments::new(), 0, 0, None);
    assert_eq!(pick_next(), Some(parent));
    let ns = current_ns();
    let found = || crate::namespace::lookup(&ns, b"/env/v", true).is_ok();
    crate::namespace::create(&ns, b"/env/v", OWRITE, 0).expect("it is made");
    let env = current_env();
    let held = Arc::strong_count(&env);

    for (flag, shares, finds) in [(0, true, true), (RFENVG, false, true), (RFCENVG, false, false)] {
        let child = rfork(RFPROC | flag, 1).expect("a child");
        mach().current.store(child, Ordering::Relaxed);
        let own = current_env();
        assert_eq!((Arc::ptr_eq(&own, &env), found()), (shares, finds));
        close_files(child);
        assert_eq!(Arc::strong_count(&own), if shares { held + 1 } else { 1 });
        drop(own);
        assert_eq!(Arc::strong_count(&env), held);
        mach().current.store(parent, Ordering::Relaxed);
    }
    while with_table(|table| table.free_slot().is_some()) {
        kproc("filler", noop, 0);
    }
    assert!(rfork(RFPROC, 1).is_err());
    assert_eq!(Arc::strong_count(&env), held);
    reset_for_test();
}

/// An `rfork` that finds no memory for a group it makes fails, whichever group
/// and allocation it is, and leaves no process and no reference behind.
#[test]
fn an_rfork_without_memory_changes_nothing() {
    let _guard = lock_for_test();
    reset_for_test();
    let aspace = crate::arch::aspace_make().expect("a space");
    let fdg = Arc::new(FdGroup::new());
    let parent = uproc("parent", aspace, Segments::new(), 0, 0, Some(Arc::clone(&fdg)));
    assert_eq!(pick_next(), Some(parent));
    let file = crate::namespace::create(&current_ns(), b"/env/v", ORDWR, 0).expect("it is made");
    crate::dev::write(&file, 0, b"value").expect("it writes");
    fdg.alloc(&file, false).expect("a free slot");
    let env = current_env();
    let held = || {
        let processes = with_table(|t| t.procs.iter().filter(|p| p.state != State::Free).count());
        let references = [Arc::strong_count(&fdg), Arc::strong_count(&file)];
        (processes, references, Arc::strong_count(&env), Arc::strong_count(&current_ns()))
    };

    for (flags, needs) in [
        (0, 2),
        (RFFDG, 3),
        (RFCFDG, 3),
        (RFNAMEG, 3),
        (RFCNAMEG, 40),
        (RFENVG, 5),
        (RFCENVG, 3),
        (RFFDG | RFNAMEG | RFENVG, 7),
    ] {
        let before = held();
        for allocations in 0..needs {
            let child =
                crate::testalloc::with_allocations(allocations, || rfork(RFPROC | flags, 1));
            assert_eq!(child, Err(crate::dev::ERR_NOMEM));
            assert_eq!(held(), before);
        }
        let child = crate::testalloc::with_allocations(needs, || rfork(RFPROC | flags, 1));
        close_files(child.expect("a child"));
    }
    reset_for_test();
}

/// A file open with [`ORCLOSE`] goes when the process that holds it ends.
#[test]
fn a_process_that_ends_removes_what_it_must() {
    let _guard = lock_for_test();
    reset_for_test();
    let aspace = crate::arch::aspace_make().expect("a space");
    let fdg = Arc::new(FdGroup::new());
    let parent = uproc("parent", aspace, Segments::new(), 0, 0, Some(fdg));
    assert_eq!(pick_next(), Some(parent));
    let ns = current_ns();
    let found = || crate::namespace::lookup(&ns, b"/env/v", true).is_ok();

    let child = rfork(RFPROC | RFCFDG, 1).expect("a child");
    mach().current.store(child, Ordering::Relaxed);
    let file = crate::namespace::create(&ns, b"/env/v", OWRITE | ORCLOSE, 0).expect("it is made");
    current_fds().expect("a group").alloc(&file, true).expect("a free slot");
    drop(file);
    assert!(found());
    close_files(child);
    mach().current.store(parent, Ordering::Relaxed);
    assert!(!found());
    reset_for_test();
}

/// An exec gives the process its name and arguments, and a fork's child has its
/// parent's until it execs itself.
#[test]
fn an_exec_names_the_process_and_a_fork_copies_the_name() {
    let _guard = lock_for_test();
    reset_for_test();
    let aspace = || crate::arch::aspace_make().expect("a space");
    let parent = uproc("parent", aspace(), Segments::new(), 0, 0, None);
    assert_eq!(pick_next(), Some(parent));
    let is = |pid, name: &str, text: &[u8]| {
        assert_eq!(info(pid).expect("it lives").name(NAME_LEN), name);
        assert_eq!(args(pid).expect("it lives").as_bytes(), text);
    };
    let exec = |name: &[u8], args: &[&[u8]]| {
        let args = Args::join(args);
        let loaded = Loaded {
            space: new_space_for_test(),
            file: None,
            entry: 0,
            sp: 0,
            argc: 0,
            argv: 0,
            args,
        };
        let path = [b"/bin/", name].concat();
        let qid = crate::chan::Qid { path: name.len() as u64, version: 0, ty: 0 };
        let place = crate::chan::Place { dev: crate::dev::ROOT, instance: 0, qid };
        let edition = Some(crate::proc::text::Edition { place, version: 9 });
        free_replaced(replace_image(loaded, name, &path, edition));
    };
    is(parent, "parent", b"");
    exec(b"cat", &[b"/bin/cat", b"", b"a b"]);
    is(parent, "cat", b"/bin/cat  a b");

    let child = rfork(RFPROC, 1).expect("a child");
    is(child, "cat", b"/bin/cat  a b");
    exec(b"ls", &[]);
    is(parent, "ls", b"");
    is(child, "cat", b"/bin/cat  a b");
    assert_eq!(
        (path_for_test(parent), path_for_test(child)),
        (b"/bin/ls".into(), b"/bin/cat".into())
    );
    let editions = [parent, child].map(|pid| edition_for_test(pid).expect("it has one"));
    assert_eq!(editions, ["r 0 0x2 9", "r 0 0x3 9"]);
    assert_eq!(kproc("kernel", noop, 0), child + 1);
    is(child + 1, "kernel", b"");
    assert_eq!((path_for_test(child + 1), edition_for_test(child + 1)), (b"".into(), None));

    let slot = |pid| with_table(|table| table.slot_of(pid).expect("it has a slot"));
    let mut old = child;
    let make_user = || uproc("user", aspace(), Segments::new(), 0, 0, None);
    let make_kernel = || kproc("kernel", noop, 0);
    for make in [&make_user as &dyn Fn() -> Pid, &make_kernel] {
        assert_eq!(path_for_test(old), b"/bin/cat");
        let place = slot(old);
        end_for_test(old);
        wait(old).expect("it ended");
        let new = make();
        assert_eq!((slot(new), path_for_test(new)), (place, b"".into()));
        assert_eq!(edition_for_test(new), None);
        end_for_test(new);
        wait(new).expect("it ended");
        exec(b"cat", &[]);
        old = rfork(RFPROC, 1).expect("a child");
        assert_eq!(slot(old), place);
    }
    reset_for_test();
}

/// An exec unmaps shared memory before it lets go of it, which the free of a shared
/// page checks.
#[test]
fn an_exec_lets_go_of_shared_memory() {
    use crate::segment::{Perms, Segment, USTACK_SIZE, USTKTOP};
    use crate::testspace::shared_pages;

    let _guard = lock_for_test();
    reset_for_test();
    run_for_test("old");
    let mut segments = Segments::new();
    let perms = Perms::of(Kind::Stack);
    segments.push(Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, perms)).expect("room");
    set_segments_for_test(segments);
    attach(crate::shared::Shared::new(8192).expect("memory"), true).expect("it is attached");

    let loaded = Loaded {
        space: new_space_for_test(),
        file: None,
        entry: 0,
        sp: 0,
        argc: 0,
        argv: 0,
        args: Args::join(&[]),
    };
    free_replaced(replace_image(loaded, b"new", b"", None));
    assert_eq!(shared_pages(), 0);
    reset_for_test();
}

/// The arguments a process keeps are cut at [`ARGS_LEN`] bytes, before a
/// character that does not fit whole, and are otherwise the bytes given.
#[test]
fn the_arguments_kept_are_cut_at_a_character() {
    let kept = |args: &[&[u8]]| Args::join(args).as_bytes().to_vec();
    let long = [b'x'; ARGS_LEN];
    assert_eq!(kept(&[&long]), long);
    assert_eq!(kept(&[&long, b"y"]), long);
    assert_eq!(kept(&[&long[..ARGS_LEN - 1], b"y"]), [&long[..ARGS_LEN - 1], b" "].concat());
    assert_eq!(kept(&[&long[1..], "\u{e9}".as_bytes()]), [&long[1..], b" "].concat());
    assert_eq!(kept(&[&long[2..], "\u{e9}".as_bytes()]), [&long[2..], b" "].concat());
    assert_eq!(kept(&[&long[3..], "\u{e9}".as_bytes()]), [&long[3..], b" \xc3\xa9"].concat());
    assert_eq!(kept(&[b"\xff", b"\x80"]), b"\xff \x80");
    assert_eq!(kept(&[b"\xc3"]), b"\xc3");
    assert_eq!(kept(&["\u{e9}".repeat(ARGS_LEN).as_bytes(), b"y"]).len(), ARGS_LEN - 1);
}

/// A wait for a child that is interrupted at any point fails and leaves the child for
/// the next, and a child that can be collected is, killed or not.
#[test]
fn an_interrupted_wait_collects_nobody() {
    let _guard = lock_for_test();
    for after in 0.. {
        reset_for_test();
        let parent = kproc("parent", |_| {}, 0);
        with_table(|table| table.procs[0].state = State::Running);
        mach().current.store(parent, Ordering::Relaxed);
        let child = kproc("child", |_| {}, 0);
        let go_on = move || {
            kill_for_test(parent);
            assert!(!is_asleep(parent));
            mach().current.store(parent, Ordering::Relaxed);
        };
        let (waited, cut) = crate::arch::preempt_after(after, go_on, || wait(0));
        assert_eq!(waited, Err(crate::dev::ERR_INTERRUPTED));
        assert!(with_table(|table| !table.procs[0].wait_rendez.is_sleeping()));
        with_table(|table| table.procs[0].state = State::Running);
        mach().current.store(parent, Ordering::Relaxed);
        end_for_test(child);
        assert_eq!(wait(0), Ok((child, DeathReason::new())));
        if !cut {
            return;
        }
    }
}

/// Use up the slice of the running process, as ticks do.
fn use_up_slice() {
    mach().slice_ticks.store(SLICE_TICKS, Ordering::Relaxed);
    mach().preempt_due.store(true, Ordering::Relaxed);
    preempt_check();
}

/// Put the running process to sleep, as it does itself, and give what runs next.
fn sleep_and_pick(pid: Pid) -> Option<Pid> {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("it has a slot");
        table.procs[idx].state = State::Sleeping;
    });
    mach().current.store(NO_PROCESS, Ordering::Relaxed);
    pick_next()
}

fn wake(pid: Pid) {
    with_table(|table| crate::sleep::wake_process(table, pid));
}

/// A process that is woken runs at the next interrupt's end and before those that have
/// used up their slices, but not in the middle of a slice of one that has not.
#[test]
fn a_woken_process_goes_ahead_of_busy_ones() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let [waiter, busy, other] = ["waiter", "busy", "other"].map(|name| kproc(name, noop, 0));
    assert_eq!(pick_next(), Some(waiter));
    assert_eq!(sleep_and_pick(waiter), Some(busy));

    wake(waiter);
    preempt_check();
    assert_eq!(up(), Some(busy), "its first slice is whole");
    use_up_slice();
    assert_eq!(pick_next(), Some(other));
    use_up_slice();
    assert_eq!(pick_next(), Some(waiter), "it waits for no second slice");

    assert_eq!(sleep_and_pick(waiter), Some(busy));
    for (turns, next) in (1..).zip([other, busy, other]) {
        crate::arch::set_test_monotonic_ns(turns * sched::SHARE_NS);
        wake(waiter);
        preempt_check();
        assert_eq!(pick_next(), Some(waiter));
        assert_eq!(sleep_and_pick(waiter), Some(next), "the busy ones take turns");
    }
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
}

/// The length of a tick, in nanoseconds.
const TICK_NS: u64 = 8_333_334;

/// Do what a tick does at the time `now`, and pick the next process if it ends a slice.
fn tick(now: u64) {
    crate::arch::set_test_monotonic_ns(now);
    crate::sleep::timer_tick();
    let used = mach().slice_ticks.fetch_add(1, Ordering::Relaxed) + 1;
    if used >= SLICE_TICKS {
        mach().preempt_due.store(true, Ordering::Relaxed);
    }
    preempt_check();
    if up().is_none() {
        pick_next();
    }
}

/// Put the running process to sleep until the time `until`, and pick the next.
fn sleep_until(pid: Pid, until: u64) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("it has a slot");
        table.procs[idx].timeout = Some(until);
    });
    sleep_and_pick(pid);
}

/// However many processes compute, one that sleeps runs at the tick that wakes it, or when
/// the slice of one that went ahead is over.
#[test]
fn busy_processes_hold_off_no_sleeper() {
    let _guard = lock_for_test();
    for busy in [1, 2, 6, 7, 8, 9, 20, NPROC - 1] {
        reset_for_test();
        crate::arch::set_test_monotonic_ns(0);
        let sleeper = kproc("sleeper", noop, 0);
        for _ in 0..busy {
            kproc("busy", noop, 0);
        }
        pick_next();
        let mut due = 0;
        for now in (0..1200).map(|ticks| ticks * TICK_NS) {
            tick(now);
            if up() == Some(sleeper) {
                due = now + 50_000_000;
                sleep_until(sleeper, due);
            }
            // The first turns are of new processes, each with a slice of its own.
            let is_new = now < 2 * (busy as u64 + 1) * SLICE_TICKS * TICK_NS;
            assert!(is_new || now < due + 4 * TICK_NS, "{busy} busy: late at {now}");
        }
    }
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
}

/// What a busy process had in [`run_beside`].
#[derive(Clone, Copy, Debug)]
struct Had {
    pid: Pid,
    whole_slices: u64,
    time: u64,
}

/// Run busy processes for 1200 ticks beside one that computes for a part of each tick,
/// the `percents` in turn, and sleeps for the rest.  Give what each of the busy ones
/// had, and how often the other was late.
fn run_beside(percents: [u64; 2], busy: usize) -> (Vec<Had>, usize) {
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let hog = kproc("hog", noop, 0);
    let new = |_| Had { pid: kproc("busy", noop, 0), whole_slices: 0, time: 0 };
    let mut had: Vec<Had> = (0..busy).map(new).collect();
    pick_next();
    let mut late = 0;
    let mut last = None;
    for (ticks, percent) in (0..1200).zip(percents.into_iter().cycle()) {
        tick(ticks * TICK_NS);
        let at_tick = up();
        let mut gap = TICK_NS;
        if at_tick == Some(hog) {
            gap -= TICK_NS * percent / 100;
            let end = (ticks + 1) * TICK_NS - gap;
            crate::arch::set_test_monotonic_ns(end);
            sleep_until(hog, end + 1);
        } else {
            late += 1;
        }
        let running = had.iter_mut().find(|had| Some(had.pid) == up()).expect("a busy one runs");
        running.time += gap;
        running.whole_slices += u64::from(at_tick == last && at_tick != Some(hog));
        last = at_tick;
    }
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
    (had, late)
}

/// Busy processes take turns at a whole slice every [`PATIENCE_NS`](sched::PATIENCE_NS),
/// when another leaves them hardly anything.
#[test]
fn busy_processes_get_on_however_short_the_gaps() {
    let _guard = lock_for_test();
    for busy in [1, 3] {
        let expected = 1200 * TICK_NS / (sched::PATIENCE_NS + 3 * TICK_NS) / busy as u64;
        let (had, _) = run_beside([99, 99], busy);
        assert!(had.iter().all(|had| had.whole_slices >= expected - 1), "{expected}: {had:?}");
    }
}

/// Busy processes that get their share between the others go ahead of nobody.
#[test]
fn busy_processes_with_their_share_go_ahead_of_nobody() {
    let _guard = lock_for_test();
    for busy in [1, 2, 10] {
        let (_, late) = run_beside([50, 50], busy);
        let first_turns = 2 * SLICE_TICKS as usize * (busy + 1);
        assert!(late <= first_turns, "{busy} busy: late {late} times");
    }
}

/// Busy processes get as much time as each other, though long and short gaps take turns as
/// they do.
#[test]
fn busy_processes_share_uneven_gaps_evenly() {
    let _guard = lock_for_test();
    for (percents, busy) in [([1, 99], 2), ([1, 99], 4), ([40, 99], 2), ([1, 99], 10)] {
        let (had, _) = run_beside(percents, busy);
        let times = had.iter().map(|had| had.time);
        let (least, most) = (times.clone().min().unwrap(), times.max().unwrap());
        assert!(most - least < 6 * TICK_NS, "{percents:?}: {had:?}");
    }
}

/// New processes that each use up a slice do not put off the one that waits longest.
#[test]
fn new_busy_processes_do_not_put_off_an_old_one() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let old = kproc("old", noop, 0);
    assert_eq!(pick_next(), Some(old));
    use_up_slice();
    let slice = SLICE_TICKS * TICK_NS;
    let runs = (1..).map(|slices| {
        kproc("new", noop, 0);
        kproc("new", noop, 0);
        let next = pick_next();
        crate::arch::set_test_monotonic_ns(slices * slice);
        use_up_slice();
        next
    });
    let before = runs.take(20).position(|next| next == Some(old));
    assert_eq!(before, Some(sched::PATIENCE_NS.div_ceil(slice) as usize));
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
}

/// A busy process that runs because nobody else wants to is cut short, however long the
/// last share was ago.
#[test]
fn a_busy_process_that_went_ahead_of_nobody_is_cut_short() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let [busy, waiter] = ["busy", "waiter"].map(|name| kproc(name, noop, 0));
    assert_eq!(pick_next(), Some(busy));
    use_up_slice();
    assert_eq!(pick_next(), Some(waiter));
    crate::arch::set_test_monotonic_ns(2 * sched::PATIENCE_NS);
    assert_eq!(sleep_and_pick(waiter), Some(busy));
    crate::arch::set_test_monotonic_ns(2 * sched::PATIENCE_NS + sched::SHARE_NS);
    wake(waiter);
    preempt_check();
    assert_eq!(up(), None);
    assert_eq!(pick_next(), Some(waiter));
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
}

/// A process that yields lets all others go first, new ones too.
#[test]
fn a_process_that_yields_is_behind_all_others() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let [polite, spent] = ["polite", "spent"].map(|name| kproc(name, noop, 0));
    pick_next();
    yield_now();
    assert_eq!(pick_next(), Some(spent));
    use_up_slice();
    assert_eq!(pick_next(), Some(polite));
    let new = kproc("new", noop, 0);
    yield_now();
    assert_eq!([pick_next(), pick_next(), pick_next()], [new, spent, polite].map(Some));
    reset_for_test();
}

/// A process that has used up a slice and then sleeps is as good as new when it wakes, and
/// has a whole slice, whatever was left of the last one's.
#[test]
fn a_sleep_makes_up_for_a_slice() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let [pid, busy] = ["pid", "busy"].map(|name| kproc(name, noop, 0));
    pick_next();
    use_up_slice();
    assert_eq!(pick_next(), Some(busy));
    use_up_slice();
    assert_eq!(pick_next(), Some(pid));
    assert_eq!(sleep_and_pick(pid), Some(busy));
    mach().slice_ticks.store(SLICE_TICKS - 1, Ordering::Relaxed);
    wake(pid);
    preempt_check();
    assert_eq!(pick_next(), Some(pid));
    for ticks in 1..SLICE_TICKS {
        tick(ticks);
        assert_eq!(up(), Some(pid), "its slice is whole");
    }
    let other = kproc("other", noop, 0);
    preempt_check();
    assert_eq!(up(), Some(pid), "it is not one to be cut short");
    tick(SLICE_TICKS);
    assert_eq!(up(), Some(other));
    reset_for_test();
}

/// The slice of a busy process that went ahead for its long wait is whole, though others
/// are woken.
#[test]
fn a_slice_after_a_long_wait_is_whole() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let [busy, a, b] = ["busy", "a", "b"].map(|name| kproc(name, noop, 0));
    assert_eq!(pick_next(), Some(busy));
    use_up_slice();
    assert_eq!(pick_next(), Some(a));
    crate::arch::set_test_monotonic_ns(sched::PATIENCE_NS - 1);
    assert_eq!(sleep_and_pick(a), Some(b));
    wake(a);
    crate::arch::set_test_monotonic_ns(sched::PATIENCE_NS);
    assert_eq!(sleep_and_pick(b), Some(busy));
    wake(b);
    preempt_check();
    assert_eq!(up(), Some(busy), "a wake cut it short");
    use_up_slice();
    assert_eq!([pick_next(), pick_next(), pick_next()], [a, b, busy].map(Some));
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
}

/// The wait of the busy processes starts when the first uses up its slice, however long
/// there was none.
#[test]
fn the_first_busy_process_does_not_go_ahead() {
    let _guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(10 * sched::PATIENCE_NS);
    let [busy, new] = ["busy", "new"].map(|name| kproc(name, noop, 0));
    assert_eq!(pick_next(), Some(busy));
    use_up_slice();
    assert_eq!([pick_next(), pick_next()], [new, busy].map(Some));
    crate::arch::set_test_monotonic_ns(0);
    reset_for_test();
}

/// Read the memory that the process `pid` has now.
fn read_now(pid: Pid, addr: usize, buf: &mut [u8]) -> crate::Result<usize> {
    read_memory(pid, space_of(pid)?, addr, buf)
}

/// Write to the memory that the process `pid` has now.
fn write_now(pid: Pid, addr: usize, bytes: &[u8]) -> crate::Result<usize> {
    write_memory(pid, space_of(pid)?, addr, bytes)
}
