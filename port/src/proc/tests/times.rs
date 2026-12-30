//! Tests of the times that a process is told to have run.

use super::*;
use crate::arch::{set_test_cpu_id, set_test_monotonic_ns};

/// A new table, at the time 0, with a user process that has been picked at the time 100.
fn picked_at_100() -> (std::sync::MutexGuard<'static, ()>, Pid) {
    let guard = lock_for_test();
    reset_for_test();
    set_test_cpu_id(0);
    set_test_monotonic_ns(0);
    let aspace = crate::arch::aspace_make().expect("a space");
    let pid = uproc("p", aspace, Segments::new(), 0, 0, None);
    set_test_monotonic_ns(100);
    assert_eq!(pick_next(), Some(pid));
    (guard, pid)
}

/// Be in user mode from the time `from` to `to`.
fn compute(from: u64, to: u64) {
    set_test_monotonic_ns(from);
    note::before_user(None);
    set_test_monotonic_ns(to);
    enter_kernel();
}

fn own(pid: Pid) -> [u64; 3] {
    let spent = info(pid).expect("it lives").times.own;
    [spent.user, spent.system, spent.real]
}

fn end() {
    set_test_cpu_id(0);
    set_test_monotonic_ns(0);
    reset_for_test();
}

/// Time in user mode and in the kernel are told apart, also on another CPU after a switch, and
/// what a process waits, on the run queue or asleep, is neither.
#[test]
fn time_counts_where_it_is_spent() {
    let (_guard, pid) = picked_at_100();
    compute(103, 110);
    set_test_monotonic_ns(111);
    assert_eq!(own(pid), [7, 4, 111]);
    compute(115, 135);
    set_test_monotonic_ns(136);
    yield_now();
    set_test_monotonic_ns(200);
    switch_back();
    assert_eq!(own(pid), [27, 9, 200]);

    set_test_cpu_id(1);
    set_test_monotonic_ns(1000);
    assert_eq!(pick_next(), Some(pid));
    compute(1002, 1052);
    set_test_monotonic_ns(1055);
    with_table(|table| {
        let idx = table.slot_of(pid).expect("it has a slot");
        table.procs[idx].state = State::Sleeping;
    });
    sched();
    switch_back();
    set_test_monotonic_ns(5000);
    assert_eq!(own(pid), [77, 14, 5000]);
    end();
}

/// Of a process that runs on another CPU one is told what it had at its last switch, and that
/// changes nothing of what the CPU counts.
#[test]
fn another_cpus_process_has_the_times_of_its_last_switch() {
    let (_guard, pid) = picked_at_100();
    compute(103, 110);
    set_test_monotonic_ns(120);
    crate::arch::on_test_cpu(1, || assert_eq!(own(pid), [0, 0, 120]));
    assert_eq!(own(pid), [7, 13, 120]);
    end();
}

/// The counter may be read early, and a time that seems to go back is none, nor counts twice.
#[test]
fn a_counter_read_early_takes_nothing_away() {
    let (_guard, pid) = picked_at_100();
    compute(103, 102);
    assert_eq!(own(pid)[..2], [0, 3]);
    set_test_monotonic_ns(110);
    assert_eq!(own(pid)[..2], [0, 10]);
    end();
}

/// A parent gets the times of a child when it has waited for it, with those of the child's
/// children, and the real time ends with the child.
#[test]
fn a_child_that_was_waited_for_leaves_its_times() {
    let (_guard, parent) = picked_at_100();
    let child = kproc("child", noop, 0);
    yield_now();
    set_test_monotonic_ns(200);
    assert_eq!(pick_next(), Some(child));
    compute(205, 215);
    with_table(|table| {
        let idx = table.slot_of(child).expect("it has a slot");
        table.procs[idx].times.children = Spent { user: 1000, system: 2000, real: 9000 };
        die(table, child, DeathReason::new());
    });
    set_test_monotonic_ns(217);
    sched();
    set_test_monotonic_ns(700);
    assert_eq!(pick_next(), Some(parent));
    assert_eq!(info(parent).expect("it lives").times.children, Spent::default());
    let spent = Spent { user: 1010, system: 2007, real: 117 };
    let ended = wait_ended(0).expect("it ended");
    assert_eq!((ended.pid, ended.spent), (child, spent));
    let times = info(parent).expect("it lives").times;
    assert_eq!((times.own.system, times.children), (0, spent));

    let next = kproc("next", noop, 0);
    assert_eq!(own(next), [0, 0, 0]);
    assert_eq!(info(next).expect("it lives").times.children, Spent::default());
    end();
}
