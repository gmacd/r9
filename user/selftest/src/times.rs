//! The checks of the times of processes.  An emulator may stall for any time, so none compares a
//! time with what it should be about: each rests on what can't take longer than something else.

use libr9::{Ended, Process};

use crate::interrupt::child;

/// The children that compute at once: more than there are processors, so that they move between
/// them.
const SPINNERS: usize = 8;

/// The most processors the kernel uses.
const CPUS: u64 = 4;

/// The milliseconds that a child computes, makes calls or sleeps.
const SPENT_MS: u64 = 100;

/// The turns between two looks at the time.
const TURNS: u32 = 200_000;

/// The four checks.
pub fn check() {
    check_spinners();
    check_a_sleeper();
    check_a_caller();
    check_a_grandchild();
    libr9::println!("times: ok");
}

/// What `/proc` says of this process.
fn own() -> Process {
    let own = libr9::own_pid().and_then(libr9::process);
    own.ok().flatten().unwrap_or_else(|| libr9::exits("selftest: its times can't be read"))
}

/// Compute until this process has done so for [`SPENT_MS`].
fn spin() {
    while own().user < SPENT_MS {
        (0..TURNS).for_each(|_| core::hint::spin_loop());
    }
}

/// The times that the sleeper is given.
const TRIES: usize = 10;

/// Wait for a child, which must end well.
fn ended() -> Ended {
    let ended = libr9::wait().unwrap_or_else(|err| libr9::fail("wait", err));
    if !ended.status.is_empty() {
        libr9::exits(&ended.status);
    }
    ended
}

/// Wait for a child that had none of its own, so that it can't have run for longer than it lived.
/// One that had may run at the same time as its child, whose time is in its own.
fn ended_alone() -> Ended {
    let ended = ended();
    if ended.user + ended.system > ended.real {
        libr9::println!("times: {} {} {}", ended.user, ended.system, ended.real);
        libr9::exits("selftest: a child ran for longer than it lived");
    }
    ended
}

/// Each child that computes gets to its time, and all of them have no more than the processors
/// have.  Their maker is told so by `/proc` as well.
fn check_spinners() {
    let before = own();
    for _ in 0..SPINNERS {
        child(0, || {
            spin();
            libr9::exits("")
        });
    }
    let (mut user, mut system) = (0, 0);
    for _ in 0..SPINNERS {
        let ended = ended_alone();
        if ended.user < SPENT_MS {
            libr9::exits("selftest: a child that computed has no time");
        }
        user += ended.user;
        system += ended.system;
    }
    let after = own();
    if user + system > (after.real - before.real + 1) * CPUS {
        libr9::exits("selftest: children ran for longer than there was time");
    }
    if after.children_user < before.children_user + user
        || after.children_system < before.children_system + system
    {
        libr9::exits("selftest: the times of children are missing");
    }
}

/// The time asleep is no time of the processor.  A host that stalls while the kernel works out
/// when the sleep ends makes the sleep shorter, so one good try is enough: if the time asleep did
/// count, there would be none.
fn check_a_sleeper() {
    let is_good = |_| {
        child(0, || {
            libr9::sleep(SPENT_MS);
            libr9::exits("")
        });
        let ended = ended_alone();
        ended.user + ended.system + SPENT_MS <= ended.real
    };
    if !(0..TRIES).any(is_good) {
        libr9::exits("selftest: a sleep counts as time of the processor");
    }
}

/// A child that makes calls gets to its time in the kernel.
fn check_a_caller() {
    child(0, || {
        while own().system < SPENT_MS {
            (0..1000).for_each(|_| _ = libr9::nsec());
        }
        libr9::exits("")
    });
    if ended_alone().system < SPENT_MS {
        libr9::exits("selftest: a child that made calls has no time");
    }
}

/// The time of a child has that of its own child in it.
fn check_a_grandchild() {
    child(0, || {
        child(0, || {
            spin();
            libr9::exits("")
        });
        ended_alone();
        libr9::exits("")
    });
    if ended().user < SPENT_MS {
        libr9::exits("selftest: the time of a grandchild is missing");
    }
}
