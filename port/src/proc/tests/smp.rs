//! Several CPUs at once.  The thread of a test is one CPU, and acts as another in the middle of
//! what the first does; in the last test each CPU is a thread.

use super::*;
use crate::arch::IntrStatus;
use crate::arch::{
    at_each_release, at_next_switch, on_test_cpu, preempt_after, splhi, splx, take_test_interrupts,
};
use crate::qlock::QLock;
use crate::sleep::{Rendez, sleep_ms_uninterrupted, timer_tick};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::AtomicBool;

fn setup() -> std::sync::MutexGuard<'static, ()> {
    let guard = lock_for_test();
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    guard
}

/// Make a process `name` and run it on this CPU, which has none.
fn run_new(name: &str) -> Pid {
    let pid = kproc(name, noop, 0);
    assert_eq!(pick_next(), Some(pid));
    pid
}

/// A user process whose parent is the running one.
fn child() -> Pid {
    let aspace = crate::arch::aspace_make().expect("a space");
    uproc("child", aspace, Segments::new(), 0, 0, None)
}

fn state_of(pid: Pid) -> Option<State> {
    with_table(|table| table.slot_of(pid).map(|idx| table.procs[idx].state))
}

/// A process that a kernel process makes can run and end on another CPU at once, so its maker's
/// CPU has its space loaded no more.
#[test]
fn a_new_process_is_not_loaded_where_it_was_made() {
    let _guard = setup();
    run_new("maker");
    let aspace = crate::arch::aspace_make().expect("a space");
    let perms = crate::segment::Perms::of(crate::segment::Kind::Data);
    let base = crate::segment::UZERO;
    assert!(crate::arch::aspace_map(aspace, base, crate::mem::PAGE_SIZE_4K, perms));
    assert_eq!(crate::arch::test_loaded_aspace(), Some(aspace));
    let child = uproc("child", aspace, Segments::new(), 0, 0, None);
    assert_eq!(crate::arch::test_loaded_aspace(), None);
    assert_eq!(state_of(child), Some(State::Ready));
}

/// Have the running process, which `leaves` this CPU, be made ready by `wake` on another
/// before its switch is complete, and be picked there at once.
#[track_caller]
fn is_picked_after_the_switch(leaves: impl FnOnce(), wake: impl FnOnce() + 'static) {
    let pid = up().expect("it runs");
    let has_come = Rc::new(Cell::new(false));
    let come = Rc::clone(&has_come);
    at_next_switch(move || {
        on_test_cpu(1, || {
            wake();
            assert_eq!(state_of(pid), Some(State::Ready));
            assert_eq!(pick_next(), None, "it runs on two CPUs");
        });
        come.set(true);
    });
    leaves();
    assert!(has_come.get());
    at_each_release(
        move || on_test_cpu(1, || assert_eq!(pick_next(), None, "its space is loaded here")),
        switch_back,
    );
    on_test_cpu(1, || {
        assert_eq!(pick_next(), Some(pid));
        assert_eq!(up(), Some(pid));
        assert_eq!(pick_next(), None, "it was queued twice");
    });
    assert_eq!((pick_next(), up()), (None, None));
}

/// A process that yields is picked by another CPU only once it has switched away.
#[test]
fn a_process_that_yields_is_picked_after_the_switch() {
    let _guard = setup();
    run_new("polite");
    is_picked_after_the_switch(yield_now, || ());
}

/// So is one whose slice is over.
#[test]
fn a_preempted_process_is_picked_after_the_switch() {
    let _guard = setup();
    run_new("busy");
    is_picked_after_the_switch(use_up_slice, || ());
}

/// So is one that is woken on its way to sleep on a sleep point.
#[test]
fn a_process_woken_early_is_picked_after_the_switch() {
    static POINT: Rendez = Rendez::new();
    let _guard = setup();
    run_new("sleeper");
    let tests = AtomicUsize::new(0);
    let sleep = || POINT.sleep_uninterrupted(|| tests.fetch_add(1, Ordering::Relaxed) > 0);
    is_picked_after_the_switch(sleep, || POINT.wakeup());
}

/// So is one whose time is over, by the tick of the other CPU.
#[test]
fn a_process_whose_time_is_over_early_is_picked_after_the_switch() {
    let _guard = setup();
    run_new("sleeper");
    let tick = || {
        crate::arch::set_test_monotonic_ns(50_000_000);
        timer_tick();
    };
    is_picked_after_the_switch(|| sleep_ms_uninterrupted(50), tick);
    crate::arch::set_test_monotonic_ns(0);
}

/// So is one that is killed on its way to sleep.
#[test]
fn a_process_killed_early_is_picked_after_the_switch() {
    let _guard = setup();
    let pid = run_new("sleeper");
    let sleep = || assert!(crate::sleep::sleep_ms(50).is_err());
    is_picked_after_the_switch(sleep, move || kill_for_test(pid));
}

/// So is one that is given a lock on its way to sleep for it.
#[test]
fn a_process_given_a_lock_early_is_picked_after_the_switch() {
    static LOCK: QLock<usize> = QLock::new(0);
    let _guard = setup();
    run_new("waiter");
    LOCK.hold_for_test();
    is_picked_after_the_switch(|| LOCK.with(|n| *n += 1), || LOCK.release_for_test());
    assert!(!LOCK.is_held());
}

/// So is a parent whose child ends on its way to sleep for that, and it collects the child.
#[test]
fn a_parent_told_early_is_picked_after_the_switch() {
    let _guard = setup();
    run_new("parent");
    let child = kproc("child", noop, 0);
    let ends = move || {
        assert_eq!(pick_next(), Some(child));
        with_table(|table| die(table, child, DeathReason::new()));
        sched();
        switch_back();
    };
    let wait = || assert_eq!(wait(0), Ok((child, DeathReason::new())));
    is_picked_after_the_switch(wait, ends);
}

/// A process that has its context saved and its space unloaded belongs to whoever picks it:
/// that it ends elsewhere before the first CPU goes on is not that CPU's business.
#[test]
fn a_process_that_ends_elsewhere_is_given_back_there() {
    let _guard = setup();
    run_new("parent");
    let pid = child();
    assert_eq!(pick_next(), Some(pid));
    yield_now();
    let ended = Rc::new(Cell::new(0));
    let gives_back = Rc::clone(&ended);
    let elsewhere = move || {
        on_test_cpu(1, || {
            assert_eq!(pick_next(), Some(pid));
            close_files(pid);
            with_table(|table| die(table, pid, DeathReason::new()));
            sched();
        });
        gives_back.set(gives_back.get() + 1);
    };
    // The first stop is where the scheduler has let go of the process and enables interrupts.
    let status = splhi();
    let ((), cut) = preempt_after(0, elsewhere, || after_switch(pid, IntrStatus::Enabled));
    splx(status);
    assert!(cut && ended.get() == 1);
    let stack = |pid| with_table(|table| table.procs[table.slot_of(pid).expect("a slot")].stack);
    assert_eq!(state_of(pid), Some(State::Dead), "the wrong CPU told the parent");
    assert!(stack(pid).is_some(), "its stack was freed by the wrong CPU");
    on_test_cpu(1, switch_back);
    assert_eq!(state_of(pid), Some(State::Zombie));
}

/// The steps of [`end_child_beside`]: the switch, the unloading, and the space, the stack and
/// the saved state.
const STEPS: usize = 5;

/// Run `child` on CPU 1 until it has died and that CPU has given back what it had, and `check`
/// there before each of the [`STEPS`], with the number of the step.  The child was not in user
/// mode yet, so it has a saved user state too.
fn end_child_beside(child: Pid, check: impl Fn(usize) + 'static) {
    let steps = Rc::new(Cell::new(0));
    let count = Rc::clone(&steps);
    let step = Rc::new(move || check(count.replace(count.get() + 1)));
    on_test_cpu(1, || {
        assert_eq!(pick_next(), Some(child));
        close_files(child);
        with_table(|table| die(table, child, DeathReason::from_bytes(b"done")));
        let at_switch = Rc::clone(&step);
        at_next_switch(move || at_switch());
        sched();
        at_each_release(move || step(), switch_back);
    });
    assert_eq!(steps.get(), STEPS);
}

/// Run a process on this CPU that has forked a child.
fn run_parent() -> (Pid, Pid) {
    let aspace = crate::arch::aspace_make().expect("a space");
    let parent = uproc("parent", aspace, Segments::new(), 0, 0, None);
    assert_eq!(pick_next(), Some(parent));
    (parent, rfork(RFPROC, 1).expect("a child"))
}

/// Whoever looks while a child is given back finds that it has ended, but cannot collect it and
/// is not told that it is dead.
#[test]
fn a_child_is_collected_after_all_is_given_back() {
    let _guard = setup();
    let (parent, child) = run_parent();
    end_child_beside(child, move |_| {
        on_test_cpu(0, || {
            assert_eq!(with_table(|table| collect_zombie(table, parent, 0)), None);
            assert!(!is_dead(child));
            assert_eq!(kill(child), Err(ERR_GONE));
            assert_eq!(note::post(child, &note::INTERRUPT), Err(ERR_GONE));
            assert!(info(child).is_err() && !pids().expect("memory").contains(&child));
            assert_eq!(state_of(child), Some(State::Dead));
        })
    });
    assert!(is_dead(child));
    assert_eq!(wait(child), Ok((child, DeathReason::from_bytes(b"done"))));
}

/// Have the running process wait for any child, and leave it asleep there: the call is unwound
/// where it switches.
fn wait_asleep() {
    at_next_switch(|| std::panic::resume_unwind(Box::new(())));
    let waited = std::panic::catch_unwind(|| wait(0));
    assert!(waited.is_err(), "it did not sleep: {waited:?}");
    switch_back();
}

/// A parent that begins to wait at any step sleeps until all is given back.  Then it collects
/// the child, and has none after that.
#[test]
fn a_wait_begun_at_any_step_gets_the_child_and_then_none() {
    let _guard = setup();
    for begin in 0..STEPS {
        reset_for_test();
        let (parent, child) = run_parent();
        end_child_beside(child, move |step| {
            if step == begin {
                on_test_cpu(0, wait_asleep);
            }
            assert_eq!(is_asleep(parent), step >= begin, "it was woken early");
        });
        assert_eq!(pick_next(), Some(parent), "the wakeup is lost");
        assert_eq!(wait(0), Ok((child, DeathReason::from_bytes(b"done"))));
        assert_eq!(wait(0), Err("wait: no children"));
    }
}

/// A parent that ends while a child is given back leaves the slot to the child's CPU,
/// which frees it.
#[test]
fn a_child_given_back_outlives_its_parent() {
    let _guard = setup();
    for end in 0..STEPS {
        reset_for_test();
        let (parent, child) = run_parent();
        end_child_beside(child, move |step| {
            if step == end {
                on_test_cpu(0, || {
                    close_files(parent);
                    with_table(|table| die(table, parent, DeathReason::new()));
                });
            }
            assert_eq!(state_of(child), Some(State::Dead));
        });
        assert_eq!(state_of(child), None);
    }
}

/// A tick on the CPU that gives a child back, which it can take once the space is unloaded, wakes
/// who is due and switches nothing.
#[test]
fn a_tick_while_a_child_is_given_back_only_wakes() {
    let _guard = setup();
    let (_, child) = run_parent();
    let sleeper = kproc("sleeper", noop, 0);
    on_test_cpu(2, || {
        assert_eq!(pick_next(), Some(child));
        yield_now();
        assert_eq!(pick_next(), Some(sleeper));
        sleep_until(sleeper, 50_000_000);
        yield_now();
        switch_back();
    });
    end_child_beside(child, move |step| {
        if step >= 2 {
            let status = splhi();
            crate::arch::set_test_monotonic_ns(50_000_000);
            timer_tick();
            mach().preempt_due.store(true, Ordering::Relaxed);
            preempt_check();
            splx(status);
            assert_eq!((up(), state_of(sleeper)), (None, Some(State::Ready)));
        }
    });
    assert_eq!(on_test_cpu(3, pick_next), Some(sleeper));
    crate::arch::set_test_monotonic_ns(0);
}

/// A process in the slot of one that ran on another CPU and was collected is run too.
#[test]
fn a_reused_slot_runs() {
    let _guard = setup();
    let (_, child) = run_parent();
    let slot = with_table(|table| table.slot_of(child));
    end_child_beside(child, |_| ());
    assert!(wait(child).is_ok());
    let new = kproc("new", noop, 0);
    assert_eq!(with_table(|table| table.slot_of(new)), slot);
    assert_eq!(on_test_cpu(2, pick_next), Some(new));
}

/// The tick comes, this CPU goes over to a process `other`, and the one that ran goes on at
/// the next CPU, unless it is on its way to the scheduler by then.
fn move_on(me: Pid, other: Pid) {
    let status = splhi();
    let ran = up();
    use_up_slice();
    if ran == Some(me) && up().is_none() {
        let next = crate::arch::cpu_id() + 1;
        assert_eq!(pick_next(), Some(other));
        crate::arch::set_test_cpu_id(next);
        assert_eq!(pick_next(), Some(me));
    }
    splx(status);
}

/// Run `op` as a process that is moved to another CPU at each place where the tick can come, and
/// `check` what it gave, with the process and the one that its first CPU runs then.
fn moved_at_every_stop<R>(op: impl Fn() -> R, check: impl Fn(R, Pid)) {
    let _guard = setup();
    let mut moves = 0;
    for after in 0.. {
        reset_for_test();
        crate::arch::set_test_cpu_id(0);
        let me = run_new("me");
        let other = kproc("other", noop, 0);
        let (result, cut) = preempt_after(after, move || move_on(me, other), &op);
        check(result, me);
        if crate::arch::cpu_id() == 1 {
            moves += 1;
            on_test_cpu(0, || assert_eq!(up(), Some(other), "it left the wrong CPU"));
        }
        if !cut {
            break;
        }
    }
    assert!(moves > 0);
    crate::arch::set_test_cpu_id(0);
}

/// A process finds itself, wherever it is moved while it looks.
#[test]
fn up_is_right_at_every_stop() {
    moved_at_every_stop(up, |found, me| assert_eq!(found, Some(me)));
}

/// A process that is moved on its way to the scheduler leaves the CPU that it is on then.
#[test]
fn a_moved_process_leaves_the_cpu_it_is_on() {
    moved_at_every_stop(yield_now, |(), me| {
        assert_eq!(up(), None);
        switch_back();
        assert_eq!(state_of(me), Some(State::Ready));
    });
}

/// What another CPU picks does not change how long the process of this one, whichever it is, is
/// said to have run.
#[test]
fn a_slice_is_counted_from_its_own_pick() {
    let _guard = setup();
    for cpu in 0..2 {
        reset_for_test();
        crate::arch::set_test_cpu_id(cpu);
        let [busy, next, other] = ["busy", "next", "other"].map(|name| kproc(name, noop, 0));
        assert_eq!(pick_next(), Some(busy));
        use_up_slice();
        assert_eq!(pick_next(), Some(next));
        use_up_slice();
        on_test_cpu(1 - cpu, || assert_eq!(pick_next(), Some(other)));
        crate::arch::set_test_monotonic_ns(sched::SHARE_NS);
        assert_eq!(pick_next(), Some(busy));
        crate::arch::set_test_monotonic_ns(sched::SHARE_NS * 3 / 2);
        use_up_slice();
        assert_eq!(pick_next(), Some(busy), "its turn is not over");
        crate::arch::set_test_monotonic_ns(sched::SHARE_NS * 5 / 2);
        let late = kproc("late", noop, 0);
        on_test_cpu(2, || assert_eq!(pick_next(), Some(late)));
        use_up_slice();
        assert_eq!(pick_next(), Some(next), "its turn is over");
        crate::arch::set_test_monotonic_ns(0);
    }
}

/// The interrupts that each CPU has been sent since the last look.
fn calls() -> [usize; MAX_CPUS] {
    core::array::from_fn(take_test_interrupts)
}

/// Have the CPUs `cpus` find nothing to run.
fn idle_on(cpus: impl IntoIterator<Item = usize>) {
    cpus.into_iter().for_each(|cpu| on_test_cpu(cpu, || assert_eq!(pick_next(), None)));
}

/// Each process that comes calls one idle CPU, and another one than the last.  When all are
/// called no more are, and a CPU that has not looked at the queue yet never is.
#[test]
fn each_new_process_calls_another_idle_cpu() {
    let _guard = setup();
    run_new("maker");
    idle_on([1, 3]);
    assert_eq!(calls(), [0; MAX_CPUS]);
    let first = kproc("first", noop, 0);
    assert_eq!(calls(), [0, 1, 0, 0]);
    let second = kproc("second", noop, 0);
    assert_eq!(calls(), [0, 0, 0, 1]);
    kproc("third", noop, 0);
    assert_eq!(calls(), [0; MAX_CPUS]);
    assert_eq!(on_test_cpu(3, pick_next), Some(first));
    assert_eq!(on_test_cpu(1, pick_next), Some(second));
}

/// An interrupt handler that ends the wait of its own CPU needs no interrupt for the first
/// process that it wakes, and one for the next.
#[test]
fn an_idle_cpu_calls_itself_first() {
    let _guard = setup();
    idle_on([1, 2]);
    on_test_cpu(2, || {
        let first = kproc("first", noop, 0);
        assert_eq!(calls(), [0; MAX_CPUS]);
        kproc("second", noop, 0);
        assert_eq!(calls(), [0, 1, 0, 0]);
        assert_eq!(pick_next(), Some(first));
    });
}

/// A CPU that is called and finds nothing, or that finds a process before it is called, can be
/// called again only once it idles again.
#[test]
fn a_called_cpu_idles_again() {
    let _guard = setup();
    let maker = run_new("maker");
    idle_on([1]);
    let first = kproc("first", noop, 0);
    assert_eq!(calls(), [0, 1, 0, 0]);
    on_test_cpu(2, || assert_eq!(pick_next(), Some(first), "it comes first"));
    idle_on([1]);
    let second = kproc("second", noop, 0);
    assert_eq!(calls(), [0, 1, 0, 0]);
    assert_eq!(on_test_cpu(1, pick_next), Some(second));
    kproc("third", noop, 0);
    assert_eq!((calls(), up()), ([0; MAX_CPUS], Some(maker)), "nobody idles");
}

/// A process that comes while a CPU looks, wherever that is, is found by the look or the CPU is
/// called, whose wait then ends at once.
#[test]
fn a_look_misses_no_process_that_calls_nobody() {
    let _guard = setup();
    let mut stops = 0;
    for after in 0.. {
        reset_for_test();
        let comes = || on_test_cpu(2, || _ = kproc("late", noop, 0));
        let (is_found, cut) =
            on_test_cpu(1, || preempt_after(after, comes, || sched::pick_next().is_some()));
        assert_eq!(calls(), [0, usize::from(!is_found), 0, 0], "stop {after}");
        if !cut {
            break;
        }
        stops += 1;
    }
    assert!(stops > 0);
}

/// A CPU that finds a process at a look of its own, while another is called for it, idles no more.
#[test]
fn a_cpu_that_finds_a_process_is_not_called() {
    let _guard = setup();
    run_new("maker");
    idle_on([1, 2]);
    let first = kproc("first", noop, 0);
    assert_eq!(on_test_cpu(2, pick_next), Some(first));
    kproc("second", noop, 0);
    assert_eq!(calls(), [0, 1, 0, 0]);
}

/// A process that its CPU queues once it has switched away calls nobody, since that CPU looks
/// next: one that yields, and one that another CPU has woken meanwhile.
#[test]
fn a_process_queued_by_its_own_cpu_calls_nobody() {
    let _guard = setup();
    let pid = run_new("polite");
    idle_on([1, 2]);
    yield_now();
    assert_eq!((pick_next(), calls()), (Some(pid), [0; MAX_CPUS]));
    at_next_switch(move || on_test_cpu(1, || wake(pid)));
    with_table(|table| crate::sleep::sleep_process(table, pid, Wait::Uninterrupted, None));
    sched();
    assert_eq!(state_of(pid), Some(State::Ready));
    assert_eq!((pick_next(), calls()), (Some(pid), [0; MAX_CPUS]));
}

/// When nobody idles, a process that is woken cuts short one that has used up a slice: that of
/// the CPU that wakes it, or else one on another, which is interrupted.  The next cuts short
/// another, and none cuts one that has not used up a slice.
#[test]
fn a_wake_cuts_short_a_spent_process_on_any_cpu() {
    let _guard = setup();
    for here in [0, 1] {
        reset_for_test();
        let waiters = ["a", "b", "c"].map(|name| kproc(name, noop, 0));
        assert_eq!(pick_next(), Some(waiters[0]));
        assert_eq!(waiters.map(sleep_and_pick), [Some(waiters[1]), Some(waiters[2]), None]);
        let running = ["busy", "busy", "fresh"].map(|name| kproc(name, noop, 0));
        for (cpu, pid) in running.into_iter().enumerate() {
            assert_eq!(on_test_cpu(cpu, pick_next), Some(pid));
        }
        for (cpu, pid) in running.into_iter().enumerate().take(2) {
            on_test_cpu(cpu, use_up_slice);
            assert_eq!(on_test_cpu(cpu, pick_next), Some(pid));
        }
        calls();
        let is_cut = || [0, 1, 2].map(|cpu| on_test_cpu(cpu, is_cut_short));
        let wake_on = |cpu, waiter: Pid| on_test_cpu(cpu, || wake(waiter));
        wake_on(here, waiters[0]);
        assert_eq!((calls(), is_cut()), ([0; MAX_CPUS], [here == 0, here == 1, false]));
        wake_on(2, waiters[1]);
        let called = [usize::from(here == 1), usize::from(here == 0), 0, 0];
        assert_eq!((calls(), is_cut()), (called, [true, true, false]));
        wake_on(2, waiters[2]);
        assert_eq!((calls(), is_cut()), ([0; MAX_CPUS], [true, true, false]));
        preempt_check();
        assert_eq!(up(), None);
        assert_eq!(pick_next(), Some(waiters[0]));
        assert!(!is_cut_short(), "the next one is not cut short");
    }
}

fn is_cut_short() -> bool {
    mach().preempt_due.load(Ordering::Relaxed)
}

/// Let time go by on every CPU for `ticks` ticks beside `busy` processes that only compute and
/// `hogs` that sleep for no time at all just before each tick, and so take all the time there
/// is.  Give the ticks that each busy one had and each hog.
fn run_on_all(ticks: u64, busy: usize, hogs: usize) -> [Vec<u64>; 2] {
    reset_for_test();
    crate::arch::set_test_monotonic_ns(0);
    let pids = [(busy, "busy"), (hogs, "hog")]
        .map(|(count, name)| (0..count).map(|_| kproc(name, noop, 0)).collect::<Vec<_>>());
    let mut had = [0; NPROC + 1];
    (0..MAX_CPUS).for_each(|cpu| _ = on_test_cpu(cpu, pick_next));
    for now in (1..=ticks).map(|ticks| ticks * TICK_NS) {
        for cpu in 0..MAX_CPUS {
            on_test_cpu(cpu, || {
                let pid = up().expect("no cpu idles");
                had[pid] += 1;
                if pids[1].contains(&pid) {
                    sleep_and_pick(pid);
                    wake(pid);
                }
                tick(now);
            });
        }
        for cpu in (0..MAX_CPUS).filter(|&cpu| take_test_interrupts(cpu) > 0) {
            on_test_cpu(cpu, || {
                preempt_check();
                if up().is_none() {
                    pick_next();
                }
            });
        }
    }
    crate::arch::set_test_monotonic_ns(0);
    pids.map(|pids| pids.into_iter().map(|pid| had[pid]).collect())
}

/// Programs that only compute get as much as each other on all CPUs.
#[test]
fn busy_processes_share_all_cpus() {
    let _guard = setup();
    for busy in [4, 5, 9, 30] {
        let [had, _] = run_on_all(1200, busy, 0);
        let (least, most) = (had.iter().min().unwrap(), had.iter().max().unwrap());
        assert!(most - least <= 3 * SLICE_TICKS, "{had:?}");
        assert_eq!(had.iter().sum::<u64>(), 1200 * MAX_CPUS as u64);
    }
}

/// When others would take all CPUs, those that compute get a slice of one CPU in every
/// [`PATIENCE_NS`](sched::PATIENCE_NS), each in its turn, and the others get the rest.  A slice
/// begins just before a tick here, so only one tick of it is whole.
#[test]
fn busy_processes_and_others_starve_nobody_on_all_cpus() {
    let _guard = setup();
    let ticks = 2400;
    let slices = ticks * TICK_NS / (sched::PATIENCE_NS + 3 * TICK_NS);
    for busy in [1, 3, 10] {
        let [had, others] = run_on_all(ticks, busy, 6);
        let expected = slices / busy as u64 - 1;
        assert!(had.iter().all(|&had| had >= expected), "{expected}: {had:?}");
        let most = had.iter().sum::<u64>();
        assert!(most <= ticks * MAX_CPUS as u64 / 10, "the busy ones had {most}");
        let (least, most) = (others.iter().min().unwrap(), others.iter().max().unwrap());
        assert!(most - least <= most / 10, "{others:?}");
    }
}

/// A process that is ready before it has switched away goes where it would have gone then:
/// woken, before all that have used up a slice; its slice over, behind them; and its slice cut
/// short, before them.
#[test]
fn a_process_queued_late_has_its_place() {
    let _guard = setup();
    let [a, b] = ["a", "b"].map(|name| kproc(name, noop, 0));
    assert_eq!(pick_next(), Some(a));
    use_up_slice();
    assert_eq!(pick_next(), Some(b));
    use_up_slice();
    assert_eq!(pick_next(), Some(a), "behind the others");
    crate::arch::set_test_monotonic_ns(sched::SHARE_NS / 2);
    use_up_slice();
    assert_eq!(pick_next(), Some(a), "its turn is not over");
    with_table(|table| {
        let idx = table.slot_of(a).expect("a slot");
        table.procs[idx].state = State::Sleeping;
    });
    wake(a);
    sched();
    assert_eq!(pick_next(), Some(a), "it slept");
    crate::arch::set_test_monotonic_ns(0);
}

/// The words of a saved context, which a switch writes one after the other.
const WORDS: usize = size_of::<crate::arch::ArchContext>() / size_of::<u64>();

/// How often each thread's CPU runs a process.
const RUNS: usize = if cfg!(miri) { 40 } else { 2000 };

/// Every CPU is a thread that picks a process, checks that the context it loads was saved whole,
/// by the switch that came last, has the process yield, sleep or be preempted, with
/// another CPU waking it meanwhile, and saves the context slowly.
#[test]
fn threads_switch_many_processes() {
    const PROCS: usize = 6;
    static RUNNING: [AtomicBool; PROCS] = [const { AtomicBool::new(false) }; PROCS];
    static SWITCHES: [AtomicUsize; PROCS] = [const { AtomicUsize::new(0) }; PROCS];
    let _guard = setup();
    for pid in 1..=PROCS {
        SWITCHES[pid - 1].store(0, Ordering::Relaxed);
        assert_eq!(kproc("many", noop, 0), pid);
        save_context(pid, 0);
    }
    let ran = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for cpu in 0..MAX_CPUS {
            let ran = &ran;
            scope.spawn(move || {
                crate::arch::set_test_cpu_id(cpu);
                for run in 0..RUNS {
                    let Some(pid) = pick_next() else {
                        (1..=PROCS).for_each(wake);
                        std::thread::yield_now();
                        continue;
                    };
                    let me = pid - 1;
                    assert!(!RUNNING[me].swap(true, Ordering::Relaxed), "it runs on two CPUs");
                    let switches = SWITCHES[me].load(Ordering::Relaxed);
                    assert_eq!(load_context(pid), [switches as u64; WORDS]);
                    assert_eq!(up(), Some(pid));
                    SWITCHES[me].store(switches + 1, Ordering::Relaxed);
                    at_next_switch(move || {
                        wake(pid % PROCS + 1);
                        save_context(pid, switches as u64 + 1);
                        RUNNING[me].store(false, Ordering::Relaxed);
                    });
                    match run % 3 {
                        0 => yield_now(),
                        1 => use_up_slice(),
                        _ => {
                            with_table(|table| {
                                crate::sleep::sleep_process(table, pid, Wait::Uninterrupted, None);
                            });
                            sched();
                        }
                    }
                    ran.fetch_add(1, Ordering::Relaxed);
                }
                switch_back();
            });
        }
    });
    let switches = SWITCHES.iter().map(|switches| switches.load(Ordering::Relaxed)).sum();
    assert_eq!(ran.into_inner(), switches);
    assert!(switches > RUNS, "only {switches} switches");
}

/// Every CPU is a thread that waits, when it finds nothing to run, until it is called, as one that
/// idles does with no tick coming.  The processes hand a few pieces of work around, fewer than
/// there are CPUs, and one without any sleeps until another gives it some.  So some CPU idles
/// most of the time, and a wake that is lost stops them all.  Each thread lets the others go on
/// while it has a process, or on a host with much to do one could do all the work.
#[test]
fn threads_idle_until_they_are_called() {
    const PROCS: usize = 6;
    const PIECES: usize = 3;
    static WORK: [AtomicUsize; PROCS] = [const { AtomicUsize::new(0) }; PROCS];
    let _guard = setup();
    for pid in 1..=PROCS {
        WORK[pid - 1].store(usize::from(pid <= PIECES), Ordering::Relaxed);
        assert_eq!(kproc("worker", noop, 0), pid);
    }
    let [done, waits] = [const { AtomicUsize::new(0) }; 2];
    let is_over = || done.load(Ordering::Relaxed) >= RUNS;
    // The state of the work changes only in holds of the table lock.
    let has_work = |pid: Pid| WORK[pid - 1].load(Ordering::Relaxed) > 0;
    let run = |cpu: usize, pid: Pid| {
        let is_asleep = with_table(|table| {
            if !has_work(pid) {
                crate::sleep::sleep_process(table, pid, Wait::Uninterrupted, None);
            }
            !has_work(pid)
        });
        if is_asleep {
            return sched();
        }
        std::thread::yield_now();
        let next = (pid + cpu + done.fetch_add(1, Ordering::Relaxed)) % PROCS + 1;
        with_table(|table| {
            WORK[pid - 1].fetch_sub(1, Ordering::Relaxed);
            WORK[next - 1].fetch_add(1, Ordering::Relaxed);
            crate::sleep::wake_process(table, next);
        });
        if next % 2 == 0 { yield_now() } else { use_up_slice() }
    };
    std::thread::scope(|scope| {
        for cpu in 0..MAX_CPUS {
            let (run, is_over, waits) = (&run, &is_over, &waits);
            scope.spawn(move || {
                crate::arch::set_test_cpu_id(cpu);
                while !is_over() {
                    if let Some(pid) = pick_next() {
                        run(cpu, pid);
                        continue;
                    }
                    waits.fetch_add(1, Ordering::Relaxed);
                    let start = std::time::Instant::now();
                    while take_test_interrupts(cpu) == 0 && !is_over() {
                        assert!(start.elapsed().as_secs() < 60, "cpu {cpu} is never called");
                        std::thread::yield_now();
                    }
                }
                switch_back();
            });
        }
    });
    assert!(waits.into_inner() > MAX_CPUS, "hardly a cpu idled");
}

/// Every CPU is a thread whose processes make others, end, sleep and collect, so that the slots
/// are used again all the time.  After that each process is ready, and on the run queue once, or
/// asleep, or a zombie that has a parent.
#[test]
fn threads_make_and_end_processes() {
    const ROOTS: usize = 4;
    let _guard = setup();
    for pid in 1..=ROOTS {
        assert_eq!(kproc("root", noop, 0), pid);
    }
    let [made, ended] = [const { AtomicUsize::new(0) }; 2];
    let live = |table: &Table| table.procs.iter().filter(|proc| proc.is_live()).count();
    let used = |table: &Table| table.procs.iter().filter(|proc| proc.state != State::Free).count();
    let run = |cpu, run: usize| {
        let Some(pid) = pick_next() else {
            pids().expect("memory").into_iter().for_each(wake);
            std::thread::yield_now();
            return;
        };
        match (run * 7 + cpu) % 6 {
            0 | 1 if with_table(|table| used(table)) < NPROC / 2 => {
                kproc("child", noop, 0);
                made.fetch_add(1, Ordering::Relaxed);
                yield_now();
            }
            2 | 3 if pid > ROOTS => {
                close_files(pid);
                with_table(|table| die(table, pid, DeathReason::new()));
                ended.fetch_add(1, Ordering::Relaxed);
                std::thread::yield_now();
                sched();
            }
            4 => {
                with_table(|table| while collect_zombie(table, pid, 0).is_some() {});
                use_up_slice();
            }
            _ => {
                with_table(|table| {
                    crate::sleep::sleep_process(table, pid, Wait::Uninterrupted, None);
                });
                std::thread::yield_now();
                sched();
            }
        }
    };
    std::thread::scope(|scope| {
        for cpu in 0..MAX_CPUS {
            let run = &run;
            scope.spawn(move || {
                crate::arch::set_test_cpu_id(cpu);
                (0..RUNS).for_each(|at| run(cpu, at));
                switch_back();
            });
        }
    });
    let (made, ended) = (made.into_inner(), ended.into_inner());
    assert!(ended > RUNS / 10, "only {ended} of {made} ended");
    with_table(|table| {
        assert_eq!(live(table), ROOTS + made - ended);
        let is_in = |state| table.procs.iter().filter(move |proc| proc.state == state);
        assert_eq!(table.runq.len(), is_in(State::Ready).count());
        assert_eq!(is_in(State::Running).chain(is_in(State::Dead)).count(), 0);
        assert!(table.procs.iter().all(|proc| proc.cpu.is_none()));
        assert!(is_in(State::Zombie).all(|proc| proc.parent != 0));
    });
}

/// Write `word` over the saved context of the process `pid`, whose stack this CPU is on.
fn save_context(pid: Pid, word: u64) {
    let words = context_of(pid);
    for at in 0..WORDS {
        // SAFETY: the word is in the context, which is this CPU's until the switch is over.
        unsafe { words.add(at).write(word) };
        if at == WORDS / 2 {
            std::thread::yield_now();
        }
    }
}

/// The saved context of the process `pid`, which this CPU has picked.
fn load_context(pid: Pid) -> [u64; WORDS] {
    // SAFETY: the words are in the context, which is this CPU's from the pick on.
    core::array::from_fn(|at| unsafe { context_of(pid).add(at).read() })
}

fn context_of(pid: Pid) -> *mut u64 {
    sched::context(with_table(|table| table.slot_of(pid).expect("a slot"))).cast()
}
