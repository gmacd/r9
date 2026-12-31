//! What becomes of the others when one of several processes ends that have one memory.

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

use super::broken::{WHY, end_and, fault_and, leave, state};
use super::threads::{end_all, join, setup, slot, stacks};
use super::*;
use crate::arch::{
    TestFrame, preempt_after, preempt_next, take_test_interrupts, test_loaded_aspace,
};
use crate::dev::ERR_INTERRUPTED;
use crate::proc::note::{Note, before_user, post};
use crate::segment::{THREAD_STACK_MIN as SMALL, USTACK_SIZE, UZERO};
use crate::shared::Shared;
use crate::testspace::{shared_pages, usage, with_free_pages};

/// How many points a second end tries after the first.
const POINTS: usize = 12;

/// With what the process `pid` is marked to die, if it is.
fn mark(pid: Pid) -> Option<std::string::String> {
    slot(pid, |proc| proc.dying.then(|| proc.reason.as_str().into()))
}

/// The process `pid` comes to its way to user mode, and ends there.
fn end_there(pid: Pid) {
    end_and(pid, || {}, || before_user(None));
    leave(pid);
}

/// How the process `pid` ended.
fn reason(pid: Pid) -> std::string::String {
    with_table(|table| table.procs[table.slot_of(pid).expect("a slot")].reason.as_str().into())
}

/// A kill, a note that nobody handles, and the end of all mark each member with the reason: one that
/// runs on another CPU, which is interrupted, one that sleeps and one that is stopped.  A copy goes
/// on, and so does the kernel's own process.  Nothing is left of them.
#[test]
fn all_end_with_the_reason_of_one() {
    for why in ["killed", "noted", "all"] {
        let (_guard, one, others) = setup();
        let copy = rfork(RFPROC, 1).expect("a child");
        let members = [SMALL; 4].map(|len| join(len).expect("it joins"));
        let [two, running, asleep, stopped] = members;
        while pop_ready().is_some() {}
        slot(running, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
        slot(asleep, |proc| proc.state = State::Running);
        with_table(|table| {
            crate::sleep::sleep_process(table, asleep, crate::sleep::Wait::Interruptible, None);
        });
        slot(stopped, |proc| proc.state = State::Stopped);
        take_test_interrupts(1);
        match why {
            "killed" => kill(two).expect("it lives"),
            "noted" => {
                post(two, &Note::new(b"noted").expect("a note")).expect("it lives");
                end_there(two);
            }
            _ => {
                end_and(two, || {}, || user_died(DeathReason::from_bytes(b"all")));
                leave(two);
            }
        }
        for pid in [one, running, asleep, stopped] {
            assert_eq!(mark(pid).as_deref(), Some(why));
        }
        assert_eq!((mark(copy), mark(1)), (None, None));
        assert_eq!(take_test_interrupts(1), 1);
        assert_eq!([asleep, stopped].map(state), [Some(State::Ready); 2]);
        for pid in [two, running, asleep, stopped, one] {
            if state(pid) != Some(State::Zombie) {
                end_there(pid);
            }
            if pid != one {
                assert_eq!(reason(pid), why);
            }
        }
        end_all(&[copy], others);
    }
}

/// One that calls `exits` ends alone.
#[test]
fn one_can_end_alone() {
    let (_guard, one, others) = setup();
    let [two, three] = [SMALL; 2].map(|len| join(len).expect("it joins"));
    end_and(two, || {}, || user_exited(DeathReason::from_bytes(b"done")));
    leave(two);
    assert_eq!((reason(two).as_str(), mark(one), mark(three)), ("done", None, None));
    assert_eq!(stacks(one).len(), 1);
    end_all(&[three, one], others);
}

/// Of two that fault at once the first is kept, with the text and the pages.  What is attached goes
/// with the last of the others, and all else when it is ended, whichever of these is first.
#[test]
fn one_is_kept_and_the_others_end() {
    for is_freed_first in [false, true] {
        let (_guard, one, others) = setup();
        let memory = Shared::new(1).expect("there is memory");
        attach(Arc::clone(&memory), true).expect("it is attached");
        let [two, three] = [SMALL; 2].map(|len| join(len).expect("it joins"));
        set_broken_limit(2).expect("a limit");
        fault_and(two, move || {
            assert_eq!((mark(one).as_deref(), mark(three).as_deref()), (Some(WHY), Some(WHY)));
            fault_and(three, || {});
        });
        leave(three);
        leave(two);
        assert_eq!([two, three].map(state), [Some(State::Broken), Some(State::Zombie)]);
        assert_eq!(Arc::strong_count(&memory), 2);
        if is_freed_first {
            kill(two).expect("it is kept");
        }
        end_there(one);
        assert_eq!(Arc::strong_count(&memory), 1);
        drop(memory);
        if !is_freed_first {
            set_running(1);
            let mut text = [0; 16];
            assert_eq!(read_now(two, UZERO, &mut text), Ok(16));
            assert_ne!(text, [0; 16]);
            assert_ne!(shared_pages(), 0);
            kill(two).expect("it is kept");
        }
        set_broken_limit(0).expect("a limit");
        end_all(&[], others);
    }
}

/// One that faults where none is kept, or that is killed as it lets go of its files, takes all
/// with it, and the last lets go of the text.
#[test]
fn one_that_is_not_kept_leaves_nothing() {
    let (_guard, one, others) = setup();
    let two = join(SMALL).expect("it joins");
    set_broken_limit(0).expect("a limit");
    end_there_after_a_fault(two);
    end_there(one);
    end_all(&[], others);
}

fn end_there_after_a_fault(pid: Pid) {
    fault_and(pid, || {});
    leave(pid);
    assert_eq!((state(pid), reason(pid).as_str()), (Some(State::Zombie), WHY));
}

/// One that has another program by the time that the others end goes on, and one that was marked
/// before it had it ends.  Neither has the pages of the others.
#[test]
fn an_exec_beside_an_end() {
    let (_guard, one, others) = setup();
    let [two, three] = [SMALL; 2].map(|len| join(len).expect("it joins"));
    let file = load::program(UZERO, 0, &load::PARTS);
    let load = || load_image(&&file[..], None, &[]).expect("it loads");
    let exec = |pid, loaded| {
        set_running(pid);
        free_replaced(replace_image(loaded, b"new", b"/bin/new", None));
        set_running(one);
    };
    let late = load();
    exec(two, load());
    kill(one).expect("it lives");
    assert_eq!((mark(two), mark(three).as_deref()), (None, Some("killed")));
    exec(three, late);
    end_there(three);
    assert_eq!(reason(three), "killed");
    end_there(one);
    end_all(&[two], others);
}

/// A member that ends doesn't wait for a neighbour that copies the memory, wherever that is, and
/// its stack goes all the same, in the copy too once something is changed there.
#[test]
fn an_end_beside_a_fork() {
    let (_guard, one, others) = setup();
    let (mut found, mut has_marked) = ([false; 2], false);
    for after in 0.. {
        let two = join(SMALL).expect("it joins");
        while pop_ready().is_some() {}
        let (copy, has_cut_in) =
            preempt_after(after, move || end_for_test(two), || rfork(RFPROC, 1).expect("a child"));
        assert_eq!((stacks(one).len(), state(two)), (0, Some(State::Zombie)));
        found[stacks(copy).len()] = true;
        has_marked |= stacks(copy).iter().any(|stack| !stack.perms.write);
        set_running(copy);
        end_for_test(join(SMALL).expect("it joins"));
        set_running(one);
        assert!(stacks(copy).iter().all(|stack| stack.perms.write), "one that ended is left");
        end_for_test(copy);
        for pid in [two, copy] {
            wait(pid).expect("it ended");
        }
        if !has_cut_in {
            break;
        }
    }
    assert_eq!((found, has_marked), ([true; 2], true));
    end_all(&[one], others);
}

/// One that ends just as the space is let go of, after its holder has looked for the ended, leaves
/// no stack there either.
#[test]
fn an_end_beside_the_look_for_the_ended() {
    let (_guard, one, others) = setup();
    for between in 0.. {
        let mut has_all = false;
        for after in 0.. {
            let [two, three] = [SMALL; 2].map(|len| join(len).expect("it joins"));
            while pop_ready().is_some() {}
            let ends = move || {
                end_for_test(two);
                preempt_next(between, move || end_for_test(three));
            };
            let (copy, has_cut_in) =
                preempt_after(after, ends, || rfork(RFPROC, 1).expect("a child"));
            if state(three) != Some(State::Zombie) {
                preempt_next(usize::MAX, || {});
                end_for_test(three);
            }
            assert_eq!(stacks(one).len(), 0, "{after} and {between}");
            has_all = state(two) == Some(State::Zombie);
            end_for_test(copy);
            for pid in [two, three, copy] {
                wait(pid).expect("it ended");
            }
            if !has_cut_in {
                break;
            }
        }
        assert!(has_all);
        if between == POINTS {
            break;
        }
    }
    end_all(&[one], others);
}

/// A copy of much memory is given up when the process is killed meanwhile.
#[test]
fn a_kill_ends_a_long_fork() {
    let (_guard, one, others) = setup();
    let members = [USTACK_SIZE; 8].map(|len| join(len).expect("it joins"));
    let before = usage();
    let fork = || with_free_pages(6, || rfork(RFPROC, 1));
    assert_eq!(fork(), Err(fork::ERR_NOCOPY));
    assert_eq!(test_loaded_aspace(), current_aspace(), "the caller goes on in another space");
    kill(one).expect("it lives");
    assert_eq!(fork(), Err(ERR_INTERRUPTED));
    assert_eq!(usage(), before);
    members.into_iter().chain([one]).for_each(end_there);
    end_all(&[], others);
}

/// One that is marked ends with the reason that it is marked with, whatever it wants to end with
/// itself, and another kill changes that no more.
#[test]
fn the_first_reason_is_that_of_all() {
    let (_guard, one, others) = setup();
    let members = [SMALL; 5].map(|len| join(len).expect("it joins"));
    let [two, three, four, five, six] = members;
    set_broken_limit(1).expect("a limit");
    end_and(two, || {}, || user_died(DeathReason::from_bytes(b"first")));
    fault_and(three, || {});
    end_and(four, || {}, || user_died(DeathReason::from_bytes(b"")));
    end_and(five, || {}, || user_exited(DeathReason::from_bytes(b"done")));
    [two, three, four, five].into_iter().for_each(leave);
    kill(six).expect("it lives");
    end_there(six);
    assert_eq!(members.map(reason), ["first"; 5]);
    end_there(one);
    set_broken_limit(0).expect("a limit");
    end_all(&[], others);
}

/// The process `pid` ends by `end`, and `then` runs when a tick has come `after` times meanwhile.
/// Gives whether it did.
fn end_and_after(
    pid: Pid,
    after: usize,
    then: impl FnOnce() + 'static,
    end: impl FnOnce(),
) -> bool {
    let before = up();
    set_running(pid);
    let has_run = Rc::new(Cell::new(false));
    let sink = Rc::clone(&has_run);
    let other = move || {
        if state(pid) == Some(State::Running) {
            sink.set(true);
            then();
        }
    };
    let ends = || preempt_after(after, other, end);
    assert!(catch_unwind(AssertUnwindSafe(ends)).is_err(), "it goes on");
    mach().current.store(before.unwrap_or(NO_PROCESS), Ordering::Relaxed);
    has_run.get()
}

/// A kill of one that has left by its own `exits`, and still closes its files, is not for the
/// others, and changes no reason.
#[test]
fn a_kill_of_one_that_left_ends_no_other() {
    let (_guard, one, others) = setup();
    let two = join(SMALL).expect("it joins");
    let was_killed = Rc::new(Cell::new(0));
    for after in 0.. {
        let three = join(SMALL).expect("it joins");
        let sink = Rc::clone(&was_killed);
        let kill_it = move || {
            if slot(three, |proc| proc.membership == Membership::Left) {
                assert_eq!(kill(three), Ok(()));
                sink.update(|count| count + 1);
            }
        };
        let end = || user_exited(DeathReason::from_bytes(b"done"));
        let has_run = end_and_after(three, after, kill_it, end);
        leave(three);
        assert_eq!((reason(three).as_str(), mark(one), mark(two)), ("done", None, None));
        wait(three).expect("it ended");
        if !has_run {
            break;
        }
    }
    assert!(was_killed.get() > 0);
    end_all(&[two, one], others);
}

/// When one that faults has begun to give up its files, which can take long, the others are marked.
#[test]
fn a_fault_marks_the_others_first() {
    let has_seen = Rc::new(Cell::new(false));
    for after in 0.. {
        let (_guard, one, others) = setup();
        let two = join(SMALL).expect("it joins");
        set_broken_limit(0).expect("a limit");
        let sink = Rc::clone(&has_seen);
        let look = move || {
            if slot(two, |proc| proc.notes.is_none()) {
                assert_eq!(mark(one).as_deref(), Some(WHY));
                sink.set(true);
            }
        };
        let frame = TestFrame { regs: [7; 31], sp: 0, pc: 0x1000, status: 0, thread: 0 };
        let has_run = end_and_after(two, after, look, || {
            user_faulted(DeathReason::from_bytes(WHY.as_bytes()), &raw const frame as usize)
        });
        leave(two);
        end_there(one);
        end_all(&[], others);
        if !has_run {
            break;
        }
    }
    assert!(has_seen.get());
}
