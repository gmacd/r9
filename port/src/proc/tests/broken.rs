//! Processes that are kept after a fault: what stays of one and what goes, who hears of its end,
//! and who frees it.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::string::String;
use std::sync::MutexGuard;

use super::load::{PARTS, program};
use super::*;
use crate::arch::{
    Owned, TestFrame, aspace_make, at_next_switch, preempt_after, set_test_monotonic_ns, splhi,
    test_aspace_number, test_loaded_aspace,
};
use crate::dev::{ERR_BADARG, ERR_INTERRUPTED, ERR_NOMEM};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::proc::note::{Note, post};
use crate::segment::{Perms, Segment, UZERO};
use crate::shared::Shared;
use crate::testspace::{shared_pages, usage, with_free_pages, with_free_spaces};

pub(super) const WHY: &str = "fault: test";

/// A process that runs and is the parent of all others, with `limit` processes kept.
fn setup(limit: usize) -> (MutexGuard<'static, ()>, Pid) {
    let guard = lock_for_test();
    reset_for_test();
    run_for_test("parent");
    assert_eq!(pop_ready(), up());
    set_broken_limit(limit).expect("a limit");
    (guard, up().expect("it runs"))
}

/// Have a process be kept that has more than a few pages, for a test that is short of them.
pub(crate) fn keep_one() -> Pid {
    set_broken_limit(1).expect("a limit");
    let (me, pid) = (up().expect("a process"), load());
    fault(pid);
    set_running(me);
    crate::arch::aspace_switch(current_aspace().expect("a space"));
    pid
}

/// A child that is not on the run queue.
fn child() -> Pid {
    let pid = load();
    assert_eq!(pop_ready(), Some(pid));
    pid
}

/// A child that has a program with a text of its own.
fn load() -> Pid {
    let file = program(UZERO, 0, &PARTS);
    let loaded = load_image(&&file[..], None, &[b"x"]).expect("it loads");
    uproc_loaded("child", loaded, Some(FdGroup::shared().expect("there is memory")))
}

/// The process `pid` faults, on some CPU, and switches away, before which `then` runs.
pub(super) fn fault_and(pid: Pid, then: impl FnOnce() + 'static) {
    let frame = TestFrame { regs: [7; 31], sp: 0, pc: 0x1000, status: 0, thread: 0 };
    end_and(pid, then, || {
        user_faulted(DeathReason::from_bytes(WHY.as_bytes()), &raw const frame as usize)
    });
}

/// The process `pid` ends by `end`, on some CPU, and switches away, before which `then` runs.
pub(super) fn end_and(pid: Pid, then: impl FnOnce() + 'static, end: impl FnOnce()) {
    let before = up();
    set_running(pid);
    set_cpu_for_test(pid, Some(0));
    at_next_switch(then);
    assert!(catch_unwind(AssertUnwindSafe(end)).is_err(), "it goes on");
    mach().current.store(before.unwrap_or(NO_PROCESS), Ordering::Relaxed);
}

/// The CPU of the process `pid` lets go of it.
pub(super) fn leave(pid: Pid) {
    after_switch(pid, splhi());
}

fn fault(pid: Pid) {
    fault_and(pid, || {});
    leave(pid);
}

fn broken() -> std::vec::Vec<Pid> {
    let is_it = |proc: &&Proc| proc.state == State::Broken;
    with_table(|table| table.procs.iter().filter(is_it).map(|proc| proc.pid).collect())
}

/// How the process `pid` is, or `None` when its slot is free.
pub(super) fn state(pid: Pid) -> Option<State> {
    with_table(|table| table.slot_of(pid).map(|idx| table.procs[idx].state))
}

/// The child that the running process collects without waiting.
fn collected(pid: Pid) -> Option<(Pid, String)> {
    let me = up().expect("a process");
    let ended = with_table(|table| collect_zombie(table, me, pid));
    ended.map(|ended| (ended.pid, ended.reason.as_str().into()))
}

/// One that is kept has its memory, text and registers, but no file and no notes.  Its parent
/// hears of its end once no CPU has it, once, and then it stays without a parent.
#[test]
fn a_fault_leaves_the_memory() {
    let (_guard, _) = setup(1);
    let pid = child();
    let file = Chan::new_open(crate::dev::COUNTING, crate::chan::Qid::default(), b"x", 0);
    set_file_for_test(pid, file.expect("there is memory"));
    let own = with_table(|table| {
        table.procs[table.slot_of(pid).expect("a slot")].space.as_ref().map(|its| its.aspace())
    });
    let own = test_aspace_number(own.expect("a space"));
    let text = crate::testspace::bytes(own, UZERO, 16);

    fault_and(pid, move || {
        assert_eq!(state(pid), Some(State::Broken));
        assert_eq!(read_now(pid, UZERO, &mut [0; 16]), Err(ERR_RUNNING));
        set_running(1);
        assert_eq!(collected(0), None);
        mach().current.store(pid, Ordering::Relaxed);
    });
    leave(pid);

    let mut buf = [0; 16];
    assert_eq!(read_now(pid, UZERO, &mut buf), Ok(16));
    assert_eq!(buf[..], text[..]);
    assert!(registers(pid).is_ok());
    let left = files(pid).expect("it is there");
    assert!(left.dir.is_none() && left.descriptors.is_none());
    assert_eq!(text_file(pid).err(), Some(ERR_NO_TEXT));
    assert!(segments(pid).expect("it is there").len() > 1);
    assert_eq!(post(pid, &Note::new(b"x").expect("a note")), Err(ERR_GONE));

    assert_eq!(collected(0), Some((pid, WHY.into())));
    assert_eq!(collected(0), None);
    assert_eq!(wait(0).err(), Some("wait: no children"));
    assert_eq!(state(pid), Some(State::Broken));
    let info = info(pid).expect("it is there");
    assert_eq!((info.parent, info.state), (0, State::Broken));
}

/// The parent that sleeps in a wait is woken when its child is kept.
#[test]
fn a_waiting_parent_hears_of_it() {
    let (_guard, me) = setup(1);
    let pid = child();
    set_running(me);
    let (ended, _) = preempt_after(
        usize::MAX,
        move || {
            fault(pid);
            assert_eq!(state(me), Some(State::Ready));
            set_running(me);
        },
        || wait(0),
    );
    assert_eq!(ended.map(|(pid, why)| (pid, String::from(why.as_str()))), Ok((pid, WHY.into())));
}

/// Shared memory is let go of at the fault, and the text and the pages when the process is ended.
#[test]
fn a_kill_gives_all_back() {
    let (_guard, me) = setup(2);
    let (before, shared) = (usage(), shared_pages());
    for is_collected in [true, false] {
        let pid = child();
        let memory = Shared::new(1).expect("there is memory");
        set_running(pid);
        crate::arch::aspace_switch(current_aspace().expect("a space"));
        attach(Arc::clone(&memory), true).expect("it is attached");
        set_running(me);
        fault(pid);
        assert_eq!(Arc::strong_count(&memory), 1);
        assert_ne!(usage(), before);
        if is_collected {
            assert!(collected(pid).is_some());
        }
        drop(memory);
        assert_eq!(kill(pid), Ok(()));
        assert_eq!(test_loaded_aspace(), current_aspace());
        assert_eq!((usage(), shared_pages()), (before, shared));
        assert_eq!(state(pid), (!is_collected).then_some(State::Zombie));
        assert_eq!(collected(pid), (!is_collected).then(|| (pid, WHY.into())));
        assert_eq!((state(pid), kill(pid)), (None, Err(ERR_GONE)));
    }
}

/// One that is ended while a CPU is still on its stack is freed by that CPU, once.
#[test]
fn an_end_before_the_switch_is_left_to_the_cpu() {
    let (_guard, _) = setup(1);
    let before = usage();
    for end in [|| kill(2), || set_broken_limit(0)] {
        set_broken_limit(1).expect("a limit");
        with_table(|table| table.next_pid = 2);
        let pid = child();
        fault_and(pid, move || {
            assert_eq!(end(), Ok(()));
            assert_eq!(state(pid), Some(State::Dead));
        });
        assert_ne!(usage(), before);
        leave(pid);
        assert_eq!((usage(), state(pid)), (before, Some(State::Zombie)));
        assert_eq!(collected(0), Some((pid, WHY.into())));
    }
}

/// When there is one too many the oldest ends, whichever slot it has, and a lower limit ends all
/// but the newest.
#[test]
fn the_oldest_makes_room() {
    let (_guard, _) = setup(BROKEN_DEFAULT);
    let pids: [Pid; BROKEN_DEFAULT + 2] = core::array::from_fn(|_| child());
    for &pid in pids.iter().rev() {
        fault(pid);
    }
    let mut kept = broken();
    kept.sort();
    assert_eq!(kept, pids[..BROKEN_DEFAULT]);
    assert_eq!(state(pids[BROKEN_DEFAULT + 1]), Some(State::Zombie));
    assert_eq!(set_broken_limit(1), Ok(()));
    assert_eq!(test_loaded_aspace(), current_aspace());
    assert_eq!(broken(), pids[..1]);
    assert_eq!(set_broken_limit(BROKEN_MAX + 1), Err(ERR_BADARG));
    assert_eq!(broken_limit(), 1);
}

/// None is kept when the limit says so, when it is too large, or when it has been killed, which is
/// the reason of its end then.
#[test]
fn some_are_not_kept() {
    let (_guard, _) = setup(0);
    let before = usage();
    let ends = |pid, why: &str| {
        fault(pid);
        assert_eq!(state(pid), Some(State::Zombie));
        assert_eq!(usage(), before);
        assert_eq!(collected(pid), Some((pid, why.into())));
    };
    ends(child(), WHY);
    set_broken_limit(1).expect("a limit");
    let pid = child();
    kill_for_test(pid);
    ends(pid, "killed");
    for (size, is_kept) in [(64 << 20, true), ((64 << 20) + 1, false)] {
        let mut segments = Segments::new();
        let perms = Perms::of(Kind::Bss);
        segments.push(Segment::new(Kind::Bss, UZERO, UZERO + size, perms)).expect("room");
        let pid = uproc("large", aspace_make().expect("a space"), segments, 0, 0, None);
        fault(pid);
        assert_eq!(state(pid) == Some(State::Broken), is_kept);
        let _ = kill(pid);
        assert!(collected(pid).is_some());
    }
}

/// A process that waits for a stop hears of the fault as of a stop, but a start does nothing.
#[test]
fn it_is_as_good_as_stopped() {
    let (_guard, me) = setup(1);
    let pid = child();
    set_running(me);
    set_cpu_for_test(pid, Some(0));
    let (waited, _) = preempt_after(
        usize::MAX,
        move || {
            fault(pid);
            set_running(me);
        },
        || wait_stopped(pid),
    );
    assert_eq!(waited, Ok(()));
    assert_eq!((stop(pid), wait_stopped(pid)), (Ok(()), Ok(())));
    assert_eq!((start(pid), start_and_wait(pid)), (Err(ERR_NOT_STOPPED), Err(ERR_NOT_STOPPED)));
    match stop_reason(pid) {
        Ok(Some(Reason::Broken(why))) => assert_eq!(why.as_str(), WHY),
        _ => panic!("another reason"),
    }
    assert_eq!(state(pid), Some(State::Broken));
}

/// The times of one that is kept end with its fault, for its parent too.
#[test]
fn time_ends_with_the_fault() {
    let (_guard, _) = setup(1);
    set_test_monotonic_ns(100);
    let pid = child();
    set_test_monotonic_ns(600);
    fault(pid);
    set_test_monotonic_ns(9000);
    assert_eq!(info(pid).expect("it is there").times.own.real, 500);
    let me = up().expect("a process");
    let ended = with_table(|table| collect_zombie(table, me, 0)).expect("it ended");
    assert_eq!((ended.pid, ended.spent.real), (pid, 500));
    set_test_monotonic_ns(0);
}

/// One that waits for a stop hears of the end when the process is ended before its CPU has let go
/// of it.
#[test]
fn a_waiter_hears_of_an_early_end() {
    let (_guard, me) = setup(1);
    let pid = child();
    set_running(me);
    set_cpu_for_test(pid, Some(0));
    let (waited, _) = preempt_after(
        usize::MAX,
        move || {
            fault_and(pid, move || assert_eq!(kill(pid), Ok(())));
            leave(pid);
            set_running(me);
        },
        || wait_stopped(pid),
    );
    assert_eq!(waited, Err(ERR_GONE));
}

/// A process that is short of memory waits for one that another CPU is freeing, and tries again.
#[test]
fn a_shortage_waits_for_the_others() {
    let (_guard, me) = setup(1);
    let pid = child();
    fault_and(pid, move || assert_eq!(kill(pid), Ok(())));
    assert_eq!(state(pid), Some(State::Dead));
    set_running(me);
    set_cpu_for_test(me, Some(0));
    let mut tries = 0;
    let (made, _) = preempt_after(
        usize::MAX,
        move || {
            leave(pid);
            set_running(me);
        },
        || {
            with_room(|| {
                tries += 1;
                if state(pid) == Some(State::Zombie) { Ok(()) } else { Err(ERR_NOMEM) }
            })
        },
    );
    assert_eq!((made, tries), (Ok(()), 2));
}

/// The children of one that is kept are those of a process that has ended, and one whose parent
/// ends stays.
#[test]
fn a_kept_process_has_no_family() {
    let (_guard, me) = setup(2);
    let pid = child();
    set_running(pid);
    let (live, ended) = (child(), child());
    end_for_test(ended);
    assert_eq!(state(ended), Some(State::Zombie));
    set_running(me);
    fault(pid);
    assert_eq!((state(ended), info(live).expect("it lives").parent), (None, 0));
    end_for_test(me);
    run_for_test("another");
    assert_eq!((state(pid), info(pid).expect("it is there").parent), (Some(State::Broken), 0));
    assert_eq!(kill(pid), Ok(()));
    assert_eq!(state(pid), None);
}

/// A fork that finds no slot, no page or no space ends all that are kept, and is made then.  One
/// that fails for another reason, or finds none, ends nothing.
#[test]
fn a_shortage_ends_all() {
    let (_guard, me) = setup(2);
    let keep_two = || {
        for _ in 0..2 {
            let pid = child();
            fault(pid);
            assert!(collected(pid).is_some());
        }
        set_running(me);
        crate::arch::aspace_switch(current_aspace().expect("a space"));
    };
    keep_two();
    kill_for_test(me);
    assert_eq!(rfork(RFPROC, 1), Err(ERR_INTERRUPTED));
    assert_eq!(broken().len(), 2);
    revive_for_test(me);

    while with_table(|table| table.free_slot().is_some()) {
        kproc("filler", noop, 0);
    }
    assert!(rfork(RFPROC, 1).is_ok());
    assert_eq!(broken(), []);
    assert!(rfork(RFPROC, 1).is_ok());
    assert_eq!(rfork(RFPROC, 1), Err(fork::ERR_NOPROCS));
}

/// Whatever needs a page ends all that are kept when there is none, and tries once more.
#[test]
fn a_page_is_found() {
    let (_guard, me) = setup(1);
    set_running(me);
    let pid = child();
    fault(pid);
    let mut tries = 0;
    let made = with_free_pages(0, || {
        with_room(|| {
            tries += 1;
            if broken().is_empty() { Ok(()) } else { Err(ERR_NOMEM) }
        })
    });
    assert_eq!((made, tries, broken().len()), (Ok(()), 2, 0));
    assert_eq!(test_loaded_aspace(), current_aspace());
    assert_eq!(with_room(|| Err::<(), _>(ERR_NOMEM)), Err(ERR_NOMEM));
    let pid = child();
    fault(pid);
    assert_eq!(with_room(|| Err::<(), _>(ERR_BADARG)), Err(ERR_BADARG));
    assert_eq!(broken(), [pid]);
    assert!(with_free_spaces(0, || rfork(RFPROC, 1)).is_ok());
    assert_eq!(broken(), []);
}

/// When another ends the one that is kept while a request fails, that is tried again too, wherever
/// the other cuts in.
#[test]
fn a_shortage_that_another_ends_is_over() {
    let (_guard, _) = setup(1);
    let me = child();
    set_running(me);
    crate::arch::aspace_switch(current_aspace().expect("a space"));
    for after in 0.. {
        let kept = keep_one();
        let kill = move || assert!(matches!(kill(kept), Ok(()) | Err(ERR_GONE)));
        let fork = || with_free_pages(0, || rfork(RFPROC, 1));
        let (forked, has_cut_in) = preempt_after(after, kill, fork);
        let forked = forked.unwrap_or_else(|err| panic!("after {after}: {err}"));
        while pop_ready().is_some() {}
        end_for_test(forked);
        with_table(|table| while collect_zombie(table, me, 0).is_some() {});
        if !has_cut_in {
            break;
        }
    }
}

/// So is a write to a page that needs a copy, and others run meanwhile though it came with
/// interrupts masked.
#[test]
fn a_page_that_another_frees_is_found() {
    let (_guard, _) = setup(1);
    set_running(child());
    crate::arch::aspace_switch(current_aspace().expect("a space"));
    assert!(rfork(RFPROC, 1).is_ok());
    let segments = segments_for_test();
    let data = segments.find_kind(Kind::Data).expect("it is there");
    let kept = keep_one();
    let status = splhi();
    let has_run = std::rc::Rc::new(std::cell::Cell::new(false));
    let runs = has_run.clone();
    let kill = move || {
        runs.set(true);
        assert_eq!(kill(kept), Ok(()));
    };
    let copy = || (with_free_pages(0, || own_page(data.top - 1)), has_run.get());
    assert_eq!(preempt_after(0, kill, copy).0, (Owned::Yes, true));
    crate::arch::splx(status);
}

/// A stop that was asked for before the fault is not there to be taken back.
#[test]
fn a_kept_process_is_not_started() {
    let (_guard, me) = setup(1);
    let pid = child();
    set_running(me);
    set_cpu_for_test(pid, Some(0));
    let faults = move || {
        fault(pid);
        set_running(me);
    };
    let (stopped, _) = preempt_after(usize::MAX, faults, || stop(pid));
    assert_eq!((stopped, start(pid)), (Ok(()), Err(ERR_NOT_STOPPED)));
}

/// A program that writes to a page that it shares with its child, or grows, does so though there
/// was no page left, and finds its own space loaded.  Without one that is kept neither can be.
#[test]
fn a_program_gets_its_page() {
    let (_guard, _) = setup(1);
    let pid = child();
    set_running(pid);
    crate::arch::aspace_switch(current_aspace().expect("a space"));
    assert!(rfork(RFPROC, 1).is_ok());
    let segments = segments_for_test();
    let [data, bss] =
        [Kind::Data, Kind::Bss].map(|kind| segments.find_kind(kind).expect("it is there"));
    let copy = || own_page(data.top - 1);
    let grow = || {
        let top = bss.top.next_multiple_of(PAGE) + PAGE;
        crate::syscall::dispatch(BRK, [top as u64, 0, 0, 0, 0, 0], 1)
    };
    with_free_pages(0, || {
        assert_eq!(copy(), Owned::NoMemory);
        assert_eq!(grow(), u64::MAX);
    });
    let needs: [&dyn Fn() -> bool; 2] = [&|| copy() == Owned::Yes, &|| grow() == 0];
    for has_page in needs {
        keep_one();
        assert!(with_free_pages(0, has_page));
        assert_eq!(broken(), []);
        assert_eq!(test_loaded_aspace(), current_aspace());
    }
}
