//! Calls whose process is killed, or gets a note: each returns [`ERR`] with the error
//! string for an interrupted call, and leaves nothing behind.

use super::exec::{PARTS, exec_call, serve};
use super::mount::{failed_with, in_a_process, live, mount_call};
use super::*;
use crate::arch::{at_next_switch, preempt_after, test_loaded_aspace};
use crate::dev::ERR_INTERRUPTED;
use crate::devmnt::tests::{has_killed, stall_in_request};
use crate::proc::tests::load::program;
use crate::proc::tests::set_running;
use crate::proc::{Pid, end_for_test, is_asleep, kill_for_test, kproc, note, up};
use crate::segment::UZERO;
use crate::testspace;

/// Send the process `pid` a note.
fn note_for_test(pid: Pid) {
    note::post(pid, &note::CLOSED_PIPE).expect("it takes a note");
}

/// Do `call` in a new process, which is killed, or gets a note, at each stop on its way
/// and then asleep.  The call must fail as interrupted each time.
fn is_interrupted_at_every_stop(call: impl Fn(&mut UserPage, Pid) -> u64) {
    for interrupt in [kill_for_test, note_for_test] {
        is_ended_at_every_stop(interrupt, &call);
    }
}

fn is_ended_at_every_stop(interrupt: fn(Pid), call: impl Fn(&mut UserPage, Pid) -> u64) {
    let _lock = crate::proc::lock_for_test();
    for after in 0.. {
        let mut page = UserPage::new(2048);
        current_process_with(0, &mut page);
        let me = up().expect("a process");
        set_running(me);
        let go_on = move || {
            interrupt(me);
            assert!(!is_asleep(me), "it sleeps on");
            set_running(me);
            at_next_switch(move || set_running(me));
        };
        let (result, cut) = preempt_after(after, go_on, || call(&mut page, me));
        set_running(me);
        failed_with(result, ERR_INTERRUPTED);
        end_for_test(me);
        if !cut {
            return;
        }
    }
}

/// A long `sleep` ends.
#[test]
fn a_sleep_is_interrupted() {
    is_interrupted_at_every_stop(|_, _| dispatch(SLEEP, [3_600_000, 0, 0, 0, 0, 0], 0));
}

/// So does an `await` of a child that lives on.
#[test]
fn an_await_is_interrupted() {
    is_interrupted_at_every_stop(|page, _| {
        kproc("child", |_| {}, 0);
        dispatch(AWAIT, [page.as_mut_ptr() as u64, page.len() as u64, 0, 0, 0, 0], 0)
    });
}

/// So do a read of a pipe with nothing in it and a write of one that is full.
#[test]
fn the_waits_of_a_pipe_are_interrupted() {
    let made = |page: &mut UserPage| {
        let at = page.as_mut_ptr() as u64;
        assert_eq!(dispatch(PIPE, [at, 0, 0, 0, 0, 0], 0), 0);
        at
    };
    let read = |at| dispatch(PREAD, [0, at, 8, 0, 0, 0], 0);
    is_interrupted_at_every_stop(|page, _| read(made(page)));
    is_interrupted_at_every_stop(|page, _| {
        let at = made(page);
        let write = |len| dispatch(PWRITE, [1, at, len, 0, 0, 0], 0);
        for _ in 0..IOUNIT / 2048 {
            assert!([2048, ERR].contains(&write(2048)));
        }
        write(1)
    });
}

/// So does a read of the console.
#[test]
fn a_console_read_is_interrupted() {
    is_interrupted_at_every_stop(|page, _| {
        crate::devcons::tests::reset();
        let at = page.as_mut_ptr() as u64;
        let fd = path_call(page, OPEN, b"/dev/cons", [OREAD, 0]);
        if fd == ERR { ERR } else { dispatch(PREAD, [fd, at, 8, u64::MAX, 0, 0], 0) }
    });
}

/// An `exec` whose process is killed, or gets a note, while the server does not answer,
/// whichever of its requests that is, fails with the old program and its memory as they
/// were.
#[test]
fn an_exec_is_interrupted_in_every_request() {
    for interrupt in [kill_for_test, note_for_test] {
        an_exec_is_ended_in_every_request(interrupt);
    }
}

fn an_exec_is_ended_in_every_request(interrupt: fn(Pid)) {
    let mut was_cut = true;
    let mut n = 0;
    while was_cut {
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            let own = crate::proc::current_aspace().expect("a space");
            crate::arch::aspace_switch(own);
            serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
            let usage = testspace::usage();
            let me = up().expect("a process");
            stall_in_request(conn, n, move || interrupt(me));
            let called = exec_call(page, b"/bin/f1", &[]);
            was_cut = has_killed(conn);
            if was_cut {
                failed_with(called.expect_err("it is killed"), ERR_INTERRUPTED);
                assert_eq!((testspace::usage(), live(conn)), (usage, 1));
                assert_eq!(test_loaded_aspace(), Some(own));
            } else {
                called.expect("it is entered");
            }
        });
        n += if cfg!(miri) { 3 } else { 1 };
    }
    assert!(n > 5, "the exec was hardly cut");
}
