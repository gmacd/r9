//! The first user program: the fork test.  It forks four children — one
//! exits `one`, one `two`, one first writes a value to a static, forks a
//! grandchild that reads the static, checks it sees the value the fork
//! copied, changes its own copy of it, and exits `ok`, so the third exits
//! `three` only if its grandchild exited `ok`, and a fourth that itself
//! forks a child that exits `x` and collects it, twice in each of a tight
//! loop of twenty iterations while the other children run, exiting `four`
//! only if every await returned `x` — then awaits all four, in whatever
//! order they finish, and exits `init: 4 children ok` if it collected
//! exactly those four messages, else a message that says what it got.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::sync::atomic::{AtomicU64, Ordering};

/// The value the third child writes to [`MARK`] for its grandchild: the
/// grandchild checks it sees the value — the copy the fork made — and
/// then changes its own copy of it.
static MARK: AtomicU64 = AtomicU64::new(0);

/// The value the third child writes to [`MARK`].
const MARK_VALUE: u64 = 0x5a5a_5a5a;

/// The most bytes a wait message takes: the pid in decimal, a space, and
/// a child's whole exits message, the most the kernel's `exits` reads.
const AWAIT_BUF_LEN: usize = 24 + 1 + 64;

/// The most bytes the kernel reads of the exits message, so the message
/// init exits with on a failed check is built to fit.
const EXITS_MSG_LEN: usize = 64;

/// The number of iterations the fourth child's loop runs: twice in each
/// iteration it forks a child that exits `x` and collects it.
const FORK_LOOP_COUNT: u64 = 20;

/// The program's main: the runtime's `_start` calls it, and it is the
/// fork test.  Each child goes on from the call that made it, so the
/// call site is the child's role: the first fork's child exits `one`,
/// the second's `two`, the third's runs the third child, the fourth's
/// the fourth; the maker goes on to the next fork and, having made all
/// four, collects them.
#[unsafe(no_mangle)]
extern "C" fn main() {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("one"),
        Some(libr9::Forked::Parent(first)) => fork_two(first),
        None => libr9::exits("init: first fork failed"),
    }
}

/// The maker after the first fork: it makes the second child, which
/// exits `two`, and goes on to the third.
fn fork_two(first: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("two"),
        Some(libr9::Forked::Parent(second)) => fork_third(first, second),
        None => libr9::exits("init: second fork failed"),
    }
}

/// The maker after the second fork: it makes the third child, which
/// writes the value its grandchild checks, forks the grandchild, and
/// exits `three` only if the grandchild exited `ok`; then it goes on to
/// the fourth.
fn fork_third(first: u64, second: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            MARK.store(MARK_VALUE, Ordering::Relaxed);
            match libr9::rfork(libr9::RFPROC) {
                Some(libr9::Forked::Child) => grandchild(),
                Some(libr9::Forked::Parent(_)) => third_child(),
                None => libr9::exits("three: grandchild fork failed"),
            }
        }
        Some(libr9::Forked::Parent(third)) => fork_fourth(first, second, third),
        None => libr9::exits("init: third fork failed"),
    }
}

/// The maker after the third fork: it makes the fourth child, which
/// forks and collects children in a tight loop while the other children
/// run; then it collects the four children.
fn fork_fourth(first: u64, second: u64, third: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => fourth_child(),
        Some(libr9::Forked::Parent(fourth)) => init(first, second, third, fourth),
        None => libr9::exits("init: fourth fork failed"),
    }
}

/// The grandchild: it reads the value the third child wrote, checks it
/// sees the copy the fork made, changes its own copy of it — which the
/// third child's copy does not change — and exits `ok`.
fn grandchild() -> ! {
    if MARK.load(Ordering::Relaxed) != MARK_VALUE {
        libr9::exits("grandchild: no copy of the value");
    }
    MARK.store(MARK_VALUE + 1, Ordering::Relaxed);
    libr9::exits("ok")
}

/// The third child after the grandchild fork: it waits for the
/// grandchild and exits `three` only if the grandchild exited `ok`.
fn third_child() -> ! {
    let mut buf = [0u8; AWAIT_BUF_LEN];
    match libr9::await_child(&mut buf) {
        Some(msg) if exited_with(msg, "ok") => libr9::exits("three"),
        _ => libr9::exits("three: grandchild did not exit ok"),
    }
}

/// The fourth child: twice in each of a tight loop of twenty iterations
/// it forks a child that exits `x` and collects it, while the other
/// children run, and exits `four` only if every await returned `x`.
fn fourth_child() -> ! {
    let mut buf = [0u8; AWAIT_BUF_LEN];
    for _ in 0..FORK_LOOP_COUNT {
        fork_and_collect_x(&mut buf);
        fork_and_collect_x(&mut buf);
    }
    libr9::exits("four")
}

/// Fork a child that exits `x` and collect it, exiting with a message
/// that names the failure when the fork or the collect does not come
/// back as it must.
fn fork_and_collect_x(buf: &mut [u8]) {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("x"),
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("four: fork failed"),
    }
    match libr9::await_child(buf) {
        Some(msg) if exited_with(msg, "x") => {}
        _ => libr9::exits("four: child did not exit x"),
    }
}

/// Whether a wait message's text — what follows the pid and the space —
/// is `want`.
fn exited_with(msg: &str, want: &str) -> bool {
    match msg.find(' ') {
        Some(space) => &msg[space + 1..] == want,
        None => false,
    }
}

/// init: it awaits all four children, in whatever order they finish,
/// and exits `init: 4 children ok` if the four wait messages are the
/// four the children exit with, each from its own pid, else a message
/// that says what it got.
fn init(first: u64, second: u64, third: u64, fourth: u64) -> ! {
    let mut bufs = [[0u8; AWAIT_BUF_LEN]; 4];
    let mut matched = 0u8;
    let mut got = [0u8; EXITS_MSG_LEN];
    let prefix = b"init: got: ";
    got[..prefix.len()].copy_from_slice(prefix);
    let mut got_len = prefix.len();
    for buf in bufs.iter_mut() {
        let Some(msg) = libr9::await_child(buf) else {
            libr9::exits("init: await failed");
        };
        let (pid, text) = match msg.split_once(' ') {
            Some((p, t)) => (p.parse::<u64>().ok(), t),
            None => (None, ""),
        };
        let expected = match (pid, text) {
            (Some(p), "one") if p == first => 1,
            (Some(p), "two") if p == second => 2,
            (Some(p), "three") if p == third => 4,
            (Some(p), "four") if p == fourth => 8,
            _ => 0,
        };
        matched |= expected;
        let bytes = msg.as_bytes();
        let room = EXITS_MSG_LEN - got_len;
        let take = bytes.len().min(room);
        got[got_len..got_len + take].copy_from_slice(&bytes[..take]);
        got_len += take;
    }
    if matched == 0b1111 {
        libr9::exits("init: 4 children ok")
    } else {
        libr9::exits(core::str::from_utf8(&got[..got_len]).unwrap_or("<invalid utf-8>"))
    }
}
