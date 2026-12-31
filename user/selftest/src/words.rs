//! The checks of a wait for a word of memory, by threads and by programs that share a segment.
//!
//! `selftest words` passes a turn between two threads a million times, or as often as a number
//! says. A wakeup that is lost shows as a program that stands still.

use core::sync::atomic::AtomicU32;

use super::harness::expect;
use super::interrupt::wait_asleep;
use super::notes::{child, collect};
use super::segments::{attach, make, shut};
use super::stops::expect_sent;
use super::threads::{SMALL, call, end, start, stop_of};
use super::*;
use libr9::{RFFDG, WaitEnd, wait_word, wake_word};

/// The argument for [`many`].
pub const WORDS: &str = "words";

const WAITWORD: u64 = 32;
const WAKEWORD: u64 = 33;
const NEVER: usize = usize::MAX;

/// How often the turn is passed at each boot, by threads and by programs.
const TURNS: u32 = 10_000;
const PROGRAM_TURNS: u32 = 1000;

/// How many threads take [`LOCK`], and how often each.
const LOCKERS: u32 = 4;
const LOCKED: u32 = 2000;

/// How often a word is written after a fork.
const FORKS: u32 = 40;

static TURN: AtomicU32 = AtomicU32::new(0);
static ANSWER: AtomicU32 = AtomicU32::new(0);

/// 0 when it is free, 1 when one has it, and 2 when others may wait for it.
static LOCK: AtomicU32 = AtomicU32::new(0);
static COUNT: AtomicU32 = AtomicU32::new(0);

/// Run every check.
pub fn check() {
    check_refused();
    check_ends();
    TURN.store(0, Ordering::Relaxed);
    pass_with_a_thread(TURNS);
    check_a_lock();
    check_writes_after_forks();
    check_programs();
    check_a_stop();
    libr9::println!("words: ok");
}

/// Pass a turn as often as `count` says, or a million times, and say how long each took.
pub fn many(count: Option<&str>) {
    let count = count.and_then(|count| count.parse().ok()).unwrap_or(1_000_000);
    let begun = libr9::nsec();
    pass_with_a_thread(count);
    let each = (libr9::nsec() - begun) / i64::from(count);
    libr9::println!("words: {count} turns, {each} ns each");
}

/// The bare call, for threads.  Returns when `word` may be another than `old`.
fn sleep_at(word: &AtomicU32, old: u32) {
    let ended = call(WAITWORD, [word.as_ptr().addr(), old as usize, NEVER, 0]);
    if ended > 1 {
        end("a wait failed")
    }
}

fn wake(word: &AtomicU32, count: usize) -> usize {
    call(WAKEWORD, [word.as_ptr().addr(), count, 0, 0])
}

/// Wait until `word` is `wanted`.
fn wait_for(word: &AtomicU32, wanted: u32) {
    loop {
        match word.load(Ordering::Acquire) {
            now if now == wanted => return,
            now => sleep_at(word, now),
        }
    }
}

fn give(word: &AtomicU32, new: u32) {
    word.store(new, Ordering::Release);
    wake(word, 1);
}

/// Take each second turn of `turns`, from `first` on, and give the next to the other.
fn pass(word: &AtomicU32, first: u32, turns: u32) {
    for turn in (first..turns).step_by(2) {
        wait_for(word, turn);
        give(word, turn + 1);
    }
}

extern "C" fn passes(turns: usize) -> ! {
    pass(&TURN, 1, turns as u32);
    end("")
}

fn pass_with_a_thread(turns: u32) {
    start(passes, SMALL, turns as usize);
    pass(&TURN, 0, turns);
    collect("");
    expect(TURN.load(Ordering::Relaxed) == turns, "a turn is missing");
}

/// What can't be waited for, and what wakes nobody.
fn check_refused() {
    let at = TURN.as_ptr().addr();
    let waits = |addr: usize| call(WAITWORD, [addr, 0, 0, 0]);
    let wakes = |addr: usize| call(WAKEWORD, [addr, 1, 0, 0]);
    let is_bad = |result: usize| result == usize::MAX && libr9::last_error() == "bad address";
    for addr in [at + 1, at + 2, 0, 4, usize::MAX - 3] {
        expect(is_bad(waits(addr)), "a wait at a bad address");
    }
    expect(is_bad(wakes(at + 2)), "a wakeup of no word");
    expect([0, 4, usize::MAX - 3, at].map(wakes) == [0; 4], "somebody was woken");
    if let Ok(screen) = libr9::File::open("/dev/fb", libr9::ORDWR) {
        let at = libr9::segattach(screen.fd()).unwrap_or_else(|| libr9::exits("no screen"));
        expect(is_bad(waits(at.addr())), "a wait at a device");
        expect(libr9::segdetach(at), "a detach failed");
    }
}

/// A wait ends when the word is another, when the time comes and not before, and with a note.
fn check_ends() {
    let word = AtomicU32::new(5);
    expect(wait_word(&word, 4, None) == Ok(WaitEnd::Changed), "another word");
    expect(wait_word(&word, 5, Some(0)) == Ok(WaitEnd::TimedOut), "a time that has passed");
    let deadline = libr9::nsec() + 30_000_000;
    let mut ended = Ok(WaitEnd::Woken);
    while ended == Ok(WaitEnd::Woken) {
        ended = wait_word(&word, 5, Some(deadline));
    }
    expect(ended == Ok(WaitEnd::TimedOut) && libr9::nsec() >= deadline, "a wait ended early");
    child(RFFDG, || {
        _ = libr9::on_note(|_| true);
        libr9::alarm(20);
        let ended = wait_word(&word, 5, None);
        libr9::exits(if ended.is_err_and(|err| err == "interrupted") { "" } else { "no note" })
    });
    collect("");
    expect(wake_word(&word, 1) == 0, "one that has ended is still there");
}

extern "C" fn locks(_: usize) -> ! {
    for _ in 0..LOCKED {
        if LOCK.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {
            while LOCK.swap(2, Ordering::Acquire) != 0 {
                sleep_at(&LOCK, 2);
            }
        }
        COUNT.store(COUNT.load(Ordering::Relaxed) + 1, Ordering::Relaxed);
        if LOCK.swap(0, Ordering::Release) == 2 {
            wake(&LOCK, 1);
        }
    }
    end("")
}

/// Several threads take one lock, and none sleeps on when it is free.
fn check_a_lock() {
    (0..LOCKERS).for_each(|_| _ = start(locks, SMALL, 0));
    (0..LOCKERS).for_each(|_| collect(""));
    expect(COUNT.load(Ordering::Relaxed) == LOCKERS * LOCKED, "two had a lock at once");
}

extern "C" fn answers(_: usize) -> ! {
    for round in 1..=FORKS {
        wait_for(&TURN, round);
        give(&ANSWER, round);
    }
    end("")
}

/// A fork has the page of a word shared, so the next write gives it another page.  Who sleeps there
/// is found all the same, and not from the copy.
fn check_writes_after_forks() {
    TURN.store(0, Ordering::Relaxed);
    let member = start(answers, SMALL, 0);
    for round in 1..=FORKS {
        if round % 2 == 0 {
            wait_asleep(member);
        }
        child(RFFDG, || {
            let is_alone = wake(&TURN, 9) == 0;
            libr9::exits(if is_alone { "" } else { "a copy woke somebody" })
        });
        give(&TURN, round);
        wait_for(&ANSWER, round);
    }
    (0..=FORKS).for_each(|_| collect(""));
}

/// Two programs pass a turn in a segment that they have at different addresses.
fn check_programs() {
    let made = make("words", 4096);
    let attach = || attach("words", libr9::ORDWR).unwrap_or_else(|| libr9::exits("no segment"));
    let word_at = |at: *mut u8| {
        // SAFETY: a segment has zeroed pages, is attached until the program ends, and is used only
        // for this word.
        unsafe { AtomicU32::from_ptr(at.add(64).cast()) }
    };
    let here = attach();
    child(RFFDG, || {
        let there = attach();
        expect(there != here, "a segment is attached twice at one address");
        pass(word_at(there), 1, PROGRAM_TURNS);
        libr9::exits("")
    });
    pass(word_at(here), 0, PROGRAM_TURNS);
    collect("");
    expect(libr9::segdetach(here), "a detach failed");
    shut(made);
}

/// One that waits is asleep for a debugger, goes on waiting after that, and can be killed.
fn check_a_stop() {
    let pid = child(RFFDG, || {
        ANSWER.store(0, Ordering::Relaxed);
        wait_for(&ANSWER, 1);
    });
    wait_asleep(pid);
    expect_sent(pid, "stopall");
    expect(stop_of(pid) == "pending", "one that waits is not asleep");
    expect_sent(pid, "startall");
    wait_asleep(pid);
    expect(stop_of(pid).is_empty(), "it is still to stop");
    expect_sent(pid, "kill");
    collect("killed");
}
