//! The check of many processes at once, more than there are CPUs: they compute, sleep, fork,
//! exec, write the pages that forks share and the memory of a segment, and end.

use super::harness::expect;
use super::interrupt::child;
use super::notes::collect;
use super::segments::{attach, make, shut};
use super::*;

/// The argument with which the program runs only [`check`].
pub const CROWD: &str = "crowd";

/// The processes that start at once, and the rounds of each, which has a child in every one.
const MEMBERS: usize = 10;
const ROUNDS: u64 = 3;

/// The turns of a loop that a member takes in a round, and what it counts to in the segment.
const TURNS: u64 = 200_000;
const COUNTS: u64 = 500;

/// Pages that every process has a copy of, each filled with one number.
const WORDS: usize = 2 * 4096 / size_of::<u64>();

/// Have the members run, and look at what they counted together.
pub fn check() {
    let named = make(CROWD, size_of::<AtomicU64>());
    let Some(at) = attach(CROWD, libr9::ORDWR) else { libr9::exits("selftest: no attach") };
    // SAFETY: the segment stays attached here and in all children, its start is that of a page,
    // and all use it as this.
    let shared = unsafe { AtomicU64::from_ptr(at.cast()) };
    let mut pages = alloc::vec![0; WORDS];
    for member in 1..=MEMBERS as u64 {
        child(0, || {
            (0..ROUNDS).for_each(|round| take_round(member * ROUNDS + round, &mut pages, shared));
            libr9::exits("")
        });
    }
    (0..MEMBERS).for_each(|_| collect(""));
    let expected = 2 * MEMBERS as u64 * ROUNDS * COUNTS;
    expect(shared.load(Ordering::Relaxed) == expected, "some counts were lost");
    expect(pages.iter().all(|&word| word == 0), "a process sees what its children wrote");
    shut(named);
}

/// One round of a member.  Nobody else has the numbers `own` and `own + 100`.
fn take_round(own: u64, pages: &mut [u64], shared: &AtomicU64) {
    let count = || (0..COUNTS).for_each(|_| _ = shared.fetch_add(1, Ordering::Relaxed));
    pages.fill(own);
    child(0, || {
        let is_same = pages.iter().all(|&word| word == own);
        pages.fill(own + 100);
        count();
        libr9::sleep(own % 3);
        let is_own = pages.iter().all(|&word| word == own + 100);
        expect(is_same && is_own, "a child has other memory");
        libr9::exec("/boot/bin/test", &["a", "=", "a"]);
        libr9::exits("no exec")
    });
    let sum = (0..TURNS).fold(0, |sum: u64, turn| black_box(sum + turn));
    expect(sum == TURNS * (TURNS - 1) / 2, "a sum is wrong");
    count();
    libr9::sleep(own % 4);
    collect("");
    expect(pages.iter().all(|&word| word == own), "a parent has other memory");
}
