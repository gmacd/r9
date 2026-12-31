//! Stops of all processes that have one memory.

use super::super::stop::Trace;
use std::cell::Cell;
use std::rc::Rc;
use std::vec::Vec;

use super::broken::{fault_and, leave, state};
use super::threads::{end_all, join, setup, slot};
use super::*;
use crate::arch::{at_next_switch, splx, take_test_interrupts};
use crate::dev::{ERR_INTERRUPTED, ERR_PERM};
use crate::proc::note::before_user;
use crate::segment::{THREAD_STACK_MIN as SMALL, UZERO};

/// A debugger, which runs, the first process of a program and two others in its memory.  Of these
/// one runs on CPU 1, one is asleep and one is stopped.
struct Program {
    _guard: std::sync::MutexGuard<'static, ()>,
    others: (usize, usize),
    me: Pid,
    running: Pid,
    asleep: Pid,
    stopped: Pid,
}

fn program() -> Program {
    let (guard, running, others) = setup();
    let [asleep, stopped] = [SMALL; 2].map(|len| join(len).expect("it joins"));
    while pop_ready().is_some() {}
    slot(running, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
    slot(asleep, |proc| proc.be_still_for_test());
    slot(stopped, |proc| (proc.state, proc.cpu) = (State::Stopped, None));
    for pid in [running, asleep, stopped] {
        slot(pid, |proc| proc.has_registers = true);
    }
    let me = kproc("debugger", noop, 0);
    assert_eq!(pop_ready(), Some(me));
    debug(me);
    take_test_interrupts(1);
    Program { _guard: guard, others, me, running, asleep, stopped }
}

impl Program {
    fn all(&self) -> [Pid; 3] {
        [self.running, self.asleep, self.stopped]
    }

    /// End all, and find that nothing is left.
    fn end(self) {
        set_running(self.me);
        end_all(&self.all(), self.others);
    }
}

/// Those that have the memory of the process `pid`.
fn members(pid: Pid) -> crate::Result<Vec<Pid>> {
    super::members(space_of(pid)?)
}

/// Have the debugger run.
fn debug(me: Pid) {
    set_running(me);
    slot(me, |proc| proc.state = State::Running);
}

/// What the `ctl` of the process `pid` says, but for the pid.
fn reason(pid: Pid) -> &'static str {
    match stop_reason(pid).expect("it lives") {
        None => "",
        Some(Reason::Pending) => "pending",
        Some(Reason::Asked) => "stop",
        Some(Reason::Breakpoint) => "breakpoint",
        Some(Reason::Broken(_)) => "broken",
        Some(_) => "other",
    }
}

fn reasons(pids: [Pid; 3]) -> [&'static str; 3] {
    pids.map(reason)
}

/// The process `pid` comes to its way to user mode, and its CPU lets go of it if it stops.
fn enter(pid: Pid) {
    slot(pid, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
    set_running(pid);
    at_next_switch(move || {
        leave(pid);
        mach().current.store(pid, Ordering::Relaxed);
    });
    before_user(Some(0));
    at_next_switch(|| {});
    splx(crate::arch::IntrStatus::Enabled);
}

/// All are asked to stop, and the wait is over once the one that ran has stopped.  The one that is
/// asleep is still.  One that is born meanwhile is to stop too, and so is one that a sleeper starts after
/// the wait.
#[test]
fn all_stop() {
    let program = program();
    let (me, running, asleep) = (program.me, program.running, program.asleep);
    at_next_switch(move || {
        assert_eq!(take_test_interrupts(1), 1);
        set_running(running);
        let born = join(SMALL).expect("it joins");
        assert_eq!(reason(born), "pending");
        enter(running);
        assert!(is_asleep(me), "one still runs");
        enter(born);
        assert!(!is_asleep(me));
        debug(me);
    });
    assert_eq!(stop_all(asleep), Ok(()));
    assert_eq!(reasons(program.all()), ["stop", "pending", "stop"]);
    assert_eq!(program.all().map(|pid| slot(pid, |proc| proc.stops.waiter)), [0; 3]);
    let born = *members(asleep).expect("they live").last().expect("four");
    assert_eq!((members(born).expect("they live").len(), reason(born)), (4, "stop"));

    set_running(asleep);
    let late = join(SMALL).expect("it joins");
    enter(late);
    assert_eq!(reason(late), "stop");
    set_running(me);
    assert_eq!((start_all(late), start_all(late)), (Ok(()), Err(ERR_NOT_STOPPED)));
    assert_eq!(reasons(program.all()), ["", "", ""]);
    set_running(asleep);
    assert_eq!(reason(join(SMALL).expect("it joins")), "", "a stop was not taken back");
    set_running(me);
    let own = members(late).expect("they live").into_iter().filter(|pid| *pid > me);
    own.for_each(end_for_test);
    program.end();
}

/// All go on until one comes to a breakpoint.  Another that comes to it before it has stopped has
/// that reason too, and the wait is over when both are still.
#[test]
fn one_breakpoint_stops_all() {
    let program = program();
    let (me, running, asleep, stopped) =
        (program.me, program.running, program.asleep, program.stopped);
    let at_breakpoint = |pid| {
        slot(pid, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
        set_running(pid);
        assert!(stop_at_breakpoint(), "a fault for all");
    };
    slot(asleep, |proc| proc.stops.ask_for_test());
    at_next_switch(move || {
        assert_eq!([running, asleep, stopped].map(reason), ["", "", ""]);
        assert_eq!(state(stopped), Some(State::Ready));
        at_breakpoint(running);
        at_breakpoint(stopped);
        enter(stopped);
        assert!(is_asleep(me));
        assert_eq!([running, asleep].map(reason), ["pending", "pending"]);
        enter(running);
        assert!(!is_asleep(me));
        debug(me);
    });
    assert_eq!(start_all_and_wait(asleep), Ok(()));
    assert_eq!(reasons(program.all()), ["breakpoint", "pending", "breakpoint"]);
    program.end();
}

/// With a process that is alone each does what it does for one.
#[test]
fn alone_all_is_one() {
    type Act = fn(Pid) -> crate::Result<()>;
    let pairs: [(Act, Act); 3] =
        [(stop, stop_all), (start, start_all), (start_and_wait, start_all_and_wait)];
    let outcome = |act: Act, how: usize| {
        let (_guard, pid, others) = setup();
        slot(pid, |proc| {
            proc.has_registers = true;
            match how {
                0 => (proc.state, proc.cpu) = (State::Stopped, None),
                1 => (proc.state, proc.cpu) = (State::Running, Some(1)),
                2 => proc.be_still_for_test(),
                _ => {
                    proc.be_still_for_test();
                    proc.stops.ask_for_test();
                }
            }
        });
        let me = kproc("debugger", noop, 0);
        debug(me);
        at_next_switch(move || {
            enter(pid);
            if is_asleep(me) {
                kill_for_test(me);
            }
            debug(me);
        });
        let result = act(pid);
        let found = (result, state(pid), reason(pid), slot(pid, |proc| proc.stops.waiter));
        set_running(me);
        at_next_switch(|| {});
        end_all(&[pid], others);
        found
    };
    for (one, all) in pairs {
        for how in 0..4 {
            assert_eq!(outcome(one, how), outcome(all, how), "{how}");
        }
    }
    let _guard = lock_for_test();
    reset_for_test();
    run_for_test("debugger");
    let kernel = kproc("kernel", noop, 0);
    for (one, all) in pairs {
        assert_eq!((one(99), one(kernel)), (all(99), all(kernel)));
    }
}

/// One that ends, or gets another program, while the others are stopped ends the wait when it was the
/// last that ran.  One with another program goes on, as nobody would start it.
#[test]
fn one_that_leaves_is_not_waited_for() {
    for execs in [false, true] {
        let program = program();
        let (me, running, stopped) = (program.me, program.running, program.stopped);
        let space = space_of(running).expect("it lives");
        let file = load::program(UZERO, 0, &load::PARTS);
        let loaded = load_image(&&file[..], None, &[]).expect("it loads");
        let mut loaded = Some(loaded);
        at_next_switch(move || {
            assert!(is_asleep(me));
            set_running(running);
            let loaded = loaded.take().expect("once");
            if execs {
                free_replaced(replace_image(loaded, b"new", b"/bin/new", None));
                assert_eq!(reason(running), "");
            } else {
                super::super::space::discard(loaded.space);
                exit::close_files(running);
            }
            assert!(!is_asleep(me));
            debug(me);
        });
        assert_eq!(stop_all(stopped), Ok(()));
        let left = members(stopped).expect("they live");
        assert_eq!(super::members(space), Ok(left.clone()));
        assert_eq!(left, [program.asleep, program.stopped]);
        if execs {
            assert_eq!(members(running), Ok(Vec::from([running])));
        } else {
            with_table(|table| exit::die(table, running, DeathReason::new()));
            leave(running);
        }
        let rest = program.all().into_iter().filter(|&pid| execs || pid != running);
        end_all(&rest.collect::<Vec<_>>(), program.others);
        assert_eq!(super::members(space), Ok(Vec::new()));
    }
}

/// A fault ends the wait with the one that is kept, after the others.  When none is kept the wait
/// fails as they are gone.
#[test]
fn a_fault_ends_the_wait() {
    for limit in [1, 0] {
        let program = program();
        let (me, running, asleep, stopped) =
            (program.me, program.running, program.asleep, program.stopped);
        set_broken_limit(limit).expect("a limit");
        at_next_switch(move || {
            fault_and(running, || {});
            leave(running);
            for pid in [asleep, stopped] {
                end_for_test(pid);
            }
            assert!(!is_asleep(me));
            debug(me);
        });
        let expected = if limit == 1 { Ok(()) } else { Err(ERR_GONE) };
        assert_eq!(start_all_and_wait(stopped), expected);
        if limit == 1 {
            assert_eq!((reason(running), members(running)), ("broken", Ok(Vec::from([running]))));
            kill(running).expect("it is kept");
        }
        set_broken_limit(0).expect("a limit");
        end_all(&[], program.others);
    }
}

/// A step of one, over the call that starts another, leaves none running: the new one is to stop, and
/// an interrupt awaits it before its first instruction.
#[test]
fn one_born_in_a_step_is_to_stop() {
    let program = program();
    let (me, running) = (program.me, program.running);
    slot(running, |proc| proc.be_still_for_test());
    assert_eq!(stop_all(running), Ok(()));
    enter(running);
    set_running(me);
    let born = Rc::new(Cell::new(0));
    let sink = Rc::clone(&born);
    at_next_switch(move || {
        slot(running, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
        set_running(running);
        sink.set(join(SMALL).expect("it joins"));
        stop_after_step();
        enter(running);
        debug(me);
    });
    assert_eq!(step(running), Ok(()));
    let born = born.get();
    assert_eq!(slot(born, |proc| (proc.stops.waiter, proc.state)), (0, State::Ready));
    assert_eq!(reason(born), "pending");
    set_running(born);
    take_test_interrupts(mach().cpu);
    before_user(None);
    assert_eq!(take_test_interrupts(mach().cpu), 1);
    enter(born);
    set_running(me);
    assert_eq!(reason(born), "stop");
    assert_eq!(start_all(running), Ok(()));
    set_running(running);
    let free = join(SMALL).expect("it joins");
    assert_eq!(reason(free), "");
    set_running(me);
    [born, free].into_iter().for_each(end_for_test);
    program.end();
}

/// After a wait that was cut short, one that joins is to stop as all are.
#[test]
fn one_born_after_a_wait_was_cut_short_is_to_stop() {
    let program = program();
    let (me, running) = (program.me, program.running);
    at_next_switch(move || {
        kill_for_test(me);
        debug(me);
    });
    assert_eq!(start_all_and_wait(program.stopped), Err(ERR_INTERRUPTED));
    set_running(running);
    let born = join(SMALL).expect("it joins");
    assert_eq!(reason(born), "pending");
    set_running(born);
    assert!(stop_at_breakpoint());
    set_running(running);
    end_for_test(born);
    program.end();
}

/// A step over an exec that leaves others ends there, and the new program runs.  One that is alone
/// stops in its new program.
#[test]
fn a_step_does_not_go_into_another_program() {
    for is_alone in [false, true] {
        let program = program();
        let (me, running) = (program.me, program.running);
        let rest = [program.asleep, program.stopped];
        if is_alone {
            rest.into_iter().for_each(end_for_test);
        }
        slot(running, |proc| (proc.state, proc.cpu) = (State::Stopped, None));
        let file = load::program(UZERO, 0, &load::PARTS);
        let mut loaded = Some(load_image(&&file[..], None, &[]).expect("it loads"));
        at_next_switch(move || {
            slot(running, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
            set_running(running);
            let loaded = loaded.take().expect("once");
            free_replaced(replace_image(loaded, b"new", b"/bin/new", None));
            assert_eq!(slot(running, |proc| proc.stops.steps), is_alone);
            if is_alone {
                stop_after_step();
                enter(running);
            }
            debug(me);
        });
        let expected = if is_alone { Ok(()) } else { Err(ERR_NOT_STOPPED) };
        assert_eq!(step(running), expected);
        assert_eq!(reason(running), if is_alone { "other" } else { "" });
        set_running(me);
        let all = if is_alone { Vec::from([running]) } else { program.all().to_vec() };
        end_all(&all, program.others);
    }
}

/// A trace of one that is held is for that one alone: a note stops it, a child of a fork has none, and
/// an exec that leaves others ends it.  One that isn't held is traced as ever.
#[test]
fn a_trace_of_one_that_is_held() {
    for is_held in [true, false] {
        let program = program();
        let (me, running) = (program.me, program.running);
        slot(running, |proc| {
            (proc.state, proc.cpu) = (State::Stopped, None);
            proc.stops.is_held = is_held;
        });
        let file = load::program(UZERO, 0, &load::PARTS);
        let mut loaded = Some(load_image(&&file[..], None, &[]).expect("it loads"));
        at_next_switch(move || {
            slot(running, |proc| (proc.state, proc.cpu) = (State::Running, Some(1)));
            let trace = slot(running, |proc| proc.stops.inherited().trace);
            assert_eq!(trace, if is_held { Trace::No } else { Trace::ToEntry });
            assert_eq!(slot(running, |proc| proc.stops.trace), Trace::ToEntry);
            set_running(running);
            let loaded = loaded.take().expect("once");
            free_replaced(replace_image(loaded, b"new", b"/bin/new", None));
            let trace = slot(running, |proc| proc.stops.trace);
            assert_eq!(trace, if is_held { Trace::No } else { Trace::ToEntry });
            if !is_held {
                slot(running, |proc| proc.stops.ask_for_test());
                enter(running);
            }
            debug(me);
        });
        let expected = if is_held { Err(ERR_NOT_STOPPED) } else { Ok(()) };
        assert_eq!(calls::trace(running), expected);
        program.end();
    }
}

#[test]
fn a_note_stops_a_trace_of_one_that_is_held() {
    for is_held in [true, false] {
        let program = program();
        let running = program.running;
        note::post(running, &note::INTERRUPT).expect("it takes a note");
        let is_stopped = slot(running, |proc| {
            proc.stops.is_held = is_held;
            proc.stops.waiter = program.me;
            proc.stops.trace = Trace::ToEntry;
            stop::is_to_stop(proc)
        });
        assert_eq!(is_stopped, is_held);
        slot(running, |proc| {
            (proc.state, proc.stops.waiter) = (State::Running, 0);
            proc.stops.trace = Trace::No;
        });
        program.end();
    }
}

/// One that joins has nothing of a stop or a wait that is for its parent alone.
#[test]
fn a_stop_of_one_is_not_for_those_it_starts() {
    let program = program();
    let (me, running) = (program.me, program.running);
    slot(running, |proc| proc.be_still_for_test());
    assert_eq!((stop_all(running), start_all(running)), (Ok(()), Ok(())));
    let second = kproc("second", noop, 0);
    for was_for_all in [false, true] {
        slot(running, |proc| {
            (proc.state, proc.cpu) = (State::Running, Some(1));
            assert_eq!(proc.stops.waiter, 0);
            proc.stops.wait_for_test(was_for_all);
        });
        at_next_switch(move || {
            set_running(second);
            for pid in [program.asleep, program.stopped] {
                assert_eq!([stop_all(pid), start_all_and_wait(pid)], [Err(ERR_IN_USE); 2]);
            }
            set_running(running);
            let born = join(SMALL).expect("it joins");
            assert_eq!((slot(born, |proc| proc.stops.waiter), reason(born)), (0, ""));
            end_for_test(born);
            enter(running);
            debug(me);
        });
        assert_eq!(stop(running), Ok(()));
        assert_eq!(start(running), Ok(()));
    }
    program.end();
}

/// One that has left the memory, and is still closing its files, is gone for whoever wants to stop
/// or start all.
#[test]
fn one_that_left_stands_for_none() {
    let program = program();
    let (me, running, stopped) = (program.me, program.running, program.stopped);
    set_running(running);
    exit::close_files(running);
    set_running(me);
    let before = [program.asleep, stopped].map(reason);
    for act in [stop_all, start_all, start_all_and_wait] {
        assert_eq!(act(running), Err(ERR_GONE));
    }
    assert_eq!([program.asleep, stopped].map(reason), before);
    with_table(|table| exit::die(table, running, DeathReason::new()));
    leave(running);
    end_all(&[program.asleep, stopped], program.others);
}

/// A start of all takes back a step and a trace that have not ended.  A start of one ends a wait for
/// all, and the others are to stop, as nobody waits for them any more.
#[test]
fn a_start_leaves_nothing_behind() {
    let program = program();
    let (me, running, asleep, stopped) =
        (program.me, program.running, program.asleep, program.stopped);
    slot(asleep, |proc| {
        proc.stops.steps = true;
        proc.stops.trace = stop::Trace::ToEntry;
    });
    at_next_switch(move || {
        assert_eq!([asleep, stopped].map(reason), ["", ""]);
        let second = kproc("second", noop, 0);
        set_running(second);
        assert_eq!(start(running), Err(ERR_NOT_STOPPED));
        slot(running, |proc| proc.stops.ask_for_test());
        assert_eq!(start(running), Ok(()));
        assert!(!is_asleep(me));
        assert_eq!([running, asleep, stopped].map(reason), ["", "pending", "pending"]);
        debug(me);
    });
    assert_eq!(start_all_and_wait(stopped), Err(ERR_NOT_STOPPED));
    program.end();
}

/// Only one waits for any of them at a time.  When it is killed all have a stop to come, if it had
/// started them, and another can wait and start them.
#[test]
fn a_wait_for_all_can_be_cut_short() {
    let program = program();
    let (me, all) = (program.me, program.all());
    at_next_switch(move || {
        let second = kproc("second", noop, 0);
        set_running(second);
        for pid in all {
            assert_eq!([stop(pid), stop_all(pid), wait_stopped(pid)], [Err(ERR_IN_USE); 3]);
        }
        kill_for_test(me);
        debug(me);
    });
    assert_eq!(start_all_and_wait(program.stopped), Err(ERR_INTERRUPTED));
    assert_eq!(reasons(all), ["pending"; 3]);
    assert_eq!(all.map(|pid| slot(pid, |proc| proc.stops.waiter)), [0; 3]);
    all.into_iter().for_each(enter);
    set_running(me);
    assert_eq!(reasons(all), ["stop"; 3]);
    assert_eq!((start_all(all[1]), reasons(all)), (Ok(()), [""; 3]));
    program.end();
}

/// Who may not control one of them can do nothing to any.
#[test]
fn all_must_be_ones_own() {
    let program = program();
    let nobody = User::new(NOBODY.as_bytes()).expect("a user");
    let sender =
        uproc("sender", crate::arch::aspace_make().expect("a space"), Segments::new(), 0, 0, None);
    let group = with_table(|table| table.new_note_group());
    for pid in program.all().into_iter().chain([sender]) {
        slot(pid, |proc| (proc.user, proc.note_group) = (nobody, group));
    }
    set_running(sender);
    let own_group = with_table(|table| table.new_note_group());
    slot(program.asleep, |proc| proc.note_group = own_group);
    let before = reasons(program.all());
    for act in [stop_all, start_all, start_all_and_wait] {
        assert_eq!(act(program.running), Err(ERR_PERM));
        assert_eq!(members(program.running), Err(ERR_PERM));
        assert_eq!(reasons(program.all()), before);
    }
    slot(program.asleep, |proc| proc.note_group = group);
    assert_eq!(start_all(program.running), Ok(()));
    set_running(program.me);
    end_for_test(sender);
    program.end();
}
