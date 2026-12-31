//! Waits for a word.

use std::cell::Cell;
use std::rc::Rc;

use super::threads::{end_all, join, setup, slot};
use super::*;
use crate::arch::{Owned, at_next_switch, set_test_monotonic_ns, test_fault};
use crate::dev::{ERR_BADADDR, ERR_INTERRUPTED};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::proc::words::wait_while;
use crate::segment::{THREAD_STACK_MIN as SMALL, UZERO};
use crate::shared::Shared;
use crate::sleep::timer_tick;

const NEVER: u64 = u64::MAX;

/// A program of four threads, one of which runs.
struct Program {
    _guard: std::sync::MutexGuard<'static, ()>,
    pids: [Pid; 4],
    others: (usize, usize),
}

fn program() -> Program {
    let (guard, first, others) = setup();
    set_test_monotonic_ns(0);
    let [second, third, fourth] = [(); 3].map(|()| join(SMALL).expect("one joins"));
    Program { _guard: guard, pids: [first, second, third, fourth], others }
}

impl Program {
    fn end(self) {
        for pid in self.pids {
            slot(pid, |proc| {
                (proc.state, proc.cpu, proc.dying) = (State::Running, None, false);
            });
        }
        set_running(self.pids[0]);
        end_all(&self.pids, self.others);
    }
}

fn state(pid: Pid) -> State {
    slot(pid, |proc| proc.state)
}

/// Have `pid` wait for the word at `addr`, and run `then` once it is asleep.
fn wait_and(
    pid: Pid,
    addr: usize,
    deadline: u64,
    then: impl FnOnce() + 'static,
) -> crate::Result<Waited> {
    set_running(pid);
    at_next_switch(move || {
        assert_eq!(state(pid), State::Sleeping);
        then();
        assert!(slot(pid, |proc| proc.sleep_point.is_none() && proc.timeout.is_none()));
        slot(pid, |proc| proc.state = State::Running);
        set_running(pid);
    });
    wait_while(addr, deadline, || Ok(true))
}

/// Wake as `pid`.
fn wake_as(pid: Pid, addr: usize, count: usize) -> usize {
    set_running(pid);
    wake_word(addr, count).expect("a word")
}

/// The word is another, and the deadline has passed: neither sleeps, and the word is looked at
/// first. An address that nobody can wait at is refused, and only one that isn't a multiple of 4 to
/// wake.
#[test]
fn a_wait_that_does_not_begin() {
    let program = program();
    set_running(program.pids[0]);
    set_test_monotonic_ns(1000);
    assert_eq!(wait_while(UZERO, 1000, || Ok(false)), Ok(Waited::Changed));
    assert_eq!(wait_while(UZERO, 1000, || Ok(true)), Ok(Waited::TimedOut));
    for (addr, woken) in [(UZERO + 2, Err(ERR_BADADDR)), (0, Ok(0)), (UZERO - 4, Ok(0))] {
        assert_eq!(wait_while(addr, NEVER, || Ok(true)), Err(ERR_BADADDR));
        assert_eq!(wake_word(addr, 1), woken);
    }
    assert_eq!(state(program.pids[0]), State::Running);
    program.end();
}

/// The first to come is the first to go, up to the number asked for, and those at other words sleep
/// on.
#[test]
fn the_first_to_come_goes_first() {
    let program = program();
    let [one, two, three, four] = program.pids;
    let sleep = |pid: Pid, addr: usize| {
        set_running(pid);
        let was_asleep = Rc::new(Cell::new(false));
        let seen = was_asleep.clone();
        at_next_switch(move || seen.set(state(pid) == State::Sleeping));
        assert_eq!(wait_while(addr, NEVER, || Ok(true)), Ok(Waited::Woken));
        assert!(was_asleep.get());
    };
    sleep(three, UZERO);
    sleep(one, UZERO);
    sleep(two, UZERO + 4);
    set_running(four);
    let states = || [one, two, three].map(state);
    assert_eq!(wake_word(UZERO + 8, 9), Ok(0));
    assert_eq!(wake_word(UZERO, 0), Ok(0));
    assert_eq!(wake_word(UZERO, 1), Ok(1));
    assert_eq!(states(), [State::Sleeping, State::Sleeping, State::Ready]);
    assert_eq!(wake_word(UZERO, 9), Ok(1));
    assert_eq!(wake_word(UZERO, 9), Ok(0));
    assert_eq!(states(), [State::Ready, State::Sleeping, State::Ready]);
    program.end();
}

/// The word is changed and the wakeup sent at each moment of a wait's begin: either the change is
/// seen or the sleeper is found.
#[test]
fn no_wakeup_is_lost() {
    for is_before in [true, false] {
        let program = program();
        let [one, two, ..] = program.pids;
        let word = Rc::new(Cell::new(0));
        let wake = {
            let word = word.clone();
            move || {
                word.set(1);
                let woken = wake_as(two, UZERO, 1);
                set_running(one);
                woken
            }
        };
        set_running(one);
        let ended = if is_before {
            assert_eq!(wake(), 0);
            wait_while(UZERO, NEVER, || Ok(word.get() == 0))
        } else {
            at_next_switch(move || {
                assert_eq!(wake(), 1);
                slot(one, |proc| proc.state = State::Running);
            });
            wait_while(UZERO, NEVER, || Ok(word.get() == 0))
        };
        assert_eq!(ended, Ok(if is_before { Waited::Changed } else { Waited::Woken }));
        program.end();
    }
}

/// A page that is gone for a moment is waited for with no lock held, and then the word is looked at
/// again.  One that isn't there is an error.
#[test]
fn a_page_that_moves_is_looked_at_again() {
    let program = program();
    set_running(program.pids[0]);
    let looks = Cell::new(0);
    let is_old = || {
        looks.set(looks.get() + 1);
        if looks.get() < 3 { Err(UZERO) } else { Ok(false) }
    };
    test_fault(UZERO, 1, Owned::Yes);
    assert_eq!(wait_while(UZERO, NEVER, is_old), Ok(Waited::Changed));
    assert_eq!(looks.get(), 3);
    test_fault(UZERO, 1, Owned::NotWritable);
    assert_eq!(wait_while(UZERO, NEVER, || Err(UZERO)), Err(ERR_BADADDR));
    test_fault(0, 0, Owned::Yes);
    program.end();
}

/// A wakeup and the deadline, or a note, in one tick: whichever comes first ends the sleep, and a
/// wakeup that finds nobody any more is told so and can go to another.
#[test]
fn a_wakeup_is_used_once() {
    let wakes = |two: Pid, count: usize| assert_eq!(wake_as(two, UZERO, 1), count);
    let program = program();
    let [one, two, ..] = program.pids;
    let tick = || {
        set_test_monotonic_ns(1000);
        timer_tick();
    };
    let note = move || note::post(one, &note::INTERRUPT).expect("it lives");
    let forget = || slot(one, |proc| proc.notes = Some(note::Notes::new().expect("memory")));

    let ended = wait_and(one, UZERO, 1000, move || {
        wakes(two, 1);
        tick();
    });
    assert_eq!(ended, Ok(Waited::Woken));
    set_test_monotonic_ns(0);
    let ended = wait_and(one, UZERO, 1000, move || {
        tick();
        wakes(two, 0);
    });
    assert_eq!(ended, Ok(Waited::TimedOut));
    let ended = wait_and(one, UZERO, NEVER, move || {
        wakes(two, 1);
        note();
    });
    assert_eq!(ended, Ok(Waited::Woken));
    assert_eq!(wait_while(UZERO, NEVER, || Ok(true)), Err(ERR_INTERRUPTED));
    assert_eq!(state(one), State::Running, "it slept with a note due");
    forget();
    assert_eq!(wait_and(one, UZERO, 9000, move || wakes(two, 1)), Ok(Waited::Woken));
    let ended = wait_and(one, UZERO, NEVER, move || {
        note();
        wakes(two, 0);
    });
    assert_eq!(ended, Err(ERR_INTERRUPTED));
    forget();
    program.end();
}

/// One that dies takes no wakeup from another that waits.
#[test]
fn a_wakeup_passes_one_that_dies() {
    let program = program();
    let [one, two, three, _] = program.pids;
    set_running(one);
    assert_eq!(wait_while(UZERO, NEVER, || Ok(true)), Ok(Waited::Woken));
    set_running(two);
    assert_eq!(wait_while(UZERO, NEVER, || Ok(true)), Ok(Waited::Woken));
    with_table(|table| {
        let idx = table.slot_of(one).expect("it lives");
        table.procs[idx].dying = true;
        crate::sleep::interrupt(table, idx);
    });
    assert_eq!(wake_as(three, UZERO, 1), 1);
    assert_eq!([one, two].map(state), [State::Ready; 2]);
    assert!(slot(two, |proc| proc.is_word_woken) && !slot(one, |proc| proc.is_word_woken));
    program.end();
}

/// In shared memory those meet that have it at different addresses.  In other memory two programs
/// don't, nor do a parent and its child after a fork.
#[test]
fn what_a_word_is_known_by() {
    let (guard, one, others) = setup();
    let shared = Shared::new(PAGE).expect("memory");
    let here = attach(shared.clone(), true).expect("it is attached");
    let child = rfork(RFPROC, 1).expect("a child");
    let file = load::program(UZERO, 0, &load::PARTS);
    let loaded = load_image(&&file[..], None, &[]).expect("it loads");
    let two = uproc_loaded("two", loaded, None);
    set_running(two);
    let there = attach(shared.clone(), false).expect("it is attached");
    assert_ne!(here, there);

    for (sleeper, waker, from, to, count) in [
        (one, two, here + 8, there + 8, 1),
        (one, two, here + 8, there + 12, 0),
        (one, two, UZERO, UZERO, 0),
        (one, child, here, here, 1),
        (one, child, UZERO, UZERO, 0),
        (two, one, there, here, 1),
    ] {
        let ended = wait_and(sleeper, from, 1000, move || {
            assert_eq!(wake_as(waker, to, 9), count, "{from:#x} {to:#x}");
            set_test_monotonic_ns(1000);
            timer_tick();
        });
        set_test_monotonic_ns(0);
        assert_eq!(ended, Ok(if count > 0 { Waited::Woken } else { Waited::TimedOut }));
    }
    drop(shared);
    set_running(one);
    end_all(&[child, two, one], others);
    drop(guard);
}
