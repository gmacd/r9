//! The self-test of a space that two processes change at once.
//!
//! Two kernel processes have the same space loaded, on two CPUs when there are two.  In each round
//! one of them forks the space twice, while the other writes in it what is there already.  So a page
//! may be counted for the one and moved for the other at once.  After that both write the same pages,
//! and a page that both copied would lose what one of them wrote, or be given up twice.  In each
//! second round one reads each page until it sees what the other writes there.  So it reads while the
//! page is moved, finds none for a moment, and must look again.  Once the other has written, it must
//! see that, or it has a translation that should have gone.  The children have what was there before.

use core::sync::atomic::{AtomicUsize, Ordering};

use port::arch::{
    AddrSpace, Forked, Owned, aspace_copy_out, aspace_fork_pages, aspace_free, aspace_kernel,
    aspace_make, aspace_map, aspace_switch, is_user_page, own_page, splhi, splx, user_copy_in,
    user_copy_out,
};
use port::mcslock::IrqLock;
use port::mem::PAGE_SIZE_4K;
use port::proc::yield_now;
use port::segment::{Kind, Perms, UZERO};

const ROUNDS: usize = 200;

/// The pages of the space.
const PAGES: usize = 16;

/// How often each page is read before it is written, by one of the two.
const READS: usize = 8;

/// How long one waits at most for the other, which may have no CPU, with interrupts masked.
const WAIT_NS: u64 = 100_000;

static SPACE: IrqLock<Option<AddrSpace>> = IrqLock::new("neighbours", None);

/// How far each of the two is.
static STEPS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

/// The last round in which the second is there, and in which the space is forked.
static HERE: AtomicUsize = AtomicUsize::new(0);
static FORKED: AtomicUsize = AtomicUsize::new(0);

/// The last page that the first has written, and that the second has begun to read until it sees
/// that, counted over all rounds.
static WRITTEN: AtomicUsize = AtomicUsize::new(0);
static READING: AtomicUsize = AtomicUsize::new(0);

/// How many pages were copied or taken over, and how many reads found none and looked again.
static OWNED: AtomicUsize = AtomicUsize::new(0);
static LOOKED_AGAIN: AtomicUsize = AtomicUsize::new(0);

/// How many pages the second has seen right after the first wrote them.
static SEEN: AtomicUsize = AtomicUsize::new(0);

/// Run the test and print `neighbours: self-test ok`.  At the end all memory is back.
pub fn selftest() {
    let used = crate::pagealloc::usage_bytes().0;
    let space = aspace_make().expect("neighbours: self-test failed: no address space");
    let is_mapped = aspace_map(space, UZERO, PAGES * PAGE_SIZE_4K, Perms::of(Kind::Data));
    assert!(is_mapped, "neighbours: self-test failed: no page");
    let status = splhi();
    aspace_kernel();
    splx(status);
    SPACE.with(|its| *its = Some(space));

    let pids: [_; 2] = core::array::from_fn(|own| port::proc::kproc("neighbour", neighbour, own));
    crate::collect(pids);
    aspace_free(space);
    let left = crate::pagealloc::usage_bytes().0;
    assert!(left == used, "neighbours: self-test failed: {left:#x} bytes used, not {used:#x}");
    let counts = [&OWNED, &LOOKED_AGAIN, &SEEN].map(|count| count.load(Ordering::Relaxed));
    let [owned, again, seen] = counts;
    port::println!(
        "neighbours: self-test ok, {owned} pages owned, {again} reads looked again, {seen} pages seen"
    );
}

/// One of the two processes, which has the word `own` of each page.
fn neighbour(own: usize) {
    let space = SPACE.with(|space| *space).expect("neighbours: the space is made");
    let mut step = 0;
    let mut meet = || {
        step += 1;
        STEPS[own].store(step, Ordering::Release);
        while STEPS[1 - own].load(Ordering::Acquire) < step {
            yield_now();
        }
    };
    for round in 1..=ROUNDS {
        meet();
        let children = if own == 0 { fork_and_write(space, round) } else { follow(space, round) };
        meet();

        let status = splhi();
        aspace_switch(space);
        for (page, of) in words() {
            let found = word(page, of);
            assert!(found == round, "neighbours: self-test failed: {found} left of {round}");
        }
        aspace_kernel();
        splx(status);
        for child in children.into_iter().flatten() {
            for (page, of) in words() {
                let found = word_of(child, page, of);
                assert!(found == round - 1, "neighbours: self-test failed: {found} in a child");
            }
            aspace_free(child);
        }
    }
}

/// What the first of the two does in a round: fork `space` twice, and write its pages.
fn fork_and_write(space: AddrSpace, round: usize) -> Option<[AddrSpace; 2]> {
    wait_until(|| HERE.load(Ordering::Acquire) >= round);
    let children = [fork(space), fork(space)];
    let status = splhi();
    aspace_switch(space);
    FORKED.store(round, Ordering::Release);
    for page in 0..PAGES {
        if round % 2 == 0 {
            wait_until(|| READING.load(Ordering::Acquire) >= round * PAGES + page);
        }
        set_word(page, 0, round);
        WRITTEN.store(round * PAGES + page, Ordering::Release);
    }
    aspace_kernel();
    splx(status);
    Some(children)
}

/// What the second does: write what is there until `space` is forked, and then read and write the
/// pages.
fn follow(space: AddrSpace, round: usize) -> Option<[AddrSpace; 2]> {
    let status = splhi();
    aspace_switch(space);
    HERE.store(round, Ordering::Release);
    let is_forked = || {
        (0..PAGES).for_each(|page| set_word(page, 1, round - 1));
        FORKED.load(Ordering::Acquire) >= round
    };
    while !wait_until(is_forked) {
        aspace_kernel();
        splx(status);
        yield_now();
        splhi();
        aspace_switch(space);
    }
    for page in 0..PAGES {
        for _ in 0..READS {
            let before = word(page, 1);
            assert!(before == round - 1, "neighbours: self-test failed: {before} in {round}");
        }
        if round % 2 == 0 {
            let is_aside = round % 4 == 0;
            let read = || if is_aside { word_of(space, page, 0) } else { word(page, 0) };
            READING.store(round * PAGES + page, Ordering::Release);
            wait_until(|| read() == round);
            if WRITTEN.load(Ordering::Acquire) >= round * PAGES + page {
                let found = read();
                assert!(found == round, "neighbours: self-test failed: {found} seen in {round}");
                SEEN.fetch_add(1, Ordering::Relaxed);
            }
        }
        set_word(page, 1, round);
    }
    aspace_kernel();
    splx(status);
    None
}

/// Wait until `is_done`, for [`WAIT_NS`] at most, and say whether it is.
fn wait_until(is_done: impl Fn() -> bool) -> bool {
    let end = port::arch::monotonic_ns() + WAIT_NS;
    while !is_done() {
        if port::arch::monotonic_ns() >= end {
            return false;
        }
        core::hint::spin_loop();
    }
    true
}

/// A copy of `space`, with which that shares each of its pages.
fn fork(space: AddrSpace) -> AddrSpace {
    let child = aspace_make().expect("neighbours: self-test failed: no address space");
    let status = splhi();
    let mut forked = Forked::To(0);
    while let Forked::To(at) = forked {
        forked = aspace_fork_pages(space, child, at);
    }
    aspace_kernel();
    splx(status);
    assert!(forked == Forked::All, "neighbours: self-test failed: {forked:?}");
    child
}

fn address(page: usize, of: usize) -> usize {
    UZERO + page * PAGE_SIZE_4K + of * size_of::<usize>()
}

/// The words of both in all pages, each as its page and whose it is.
fn words() -> impl Iterator<Item = (usize, usize)> {
    (0..PAGES).flat_map(|page| [(page, 0), (page, 1)])
}

/// The word of the process `of` in the page `page` of `space`, read as a debugger does.
fn word_of(space: AddrSpace, page: usize, of: usize) -> usize {
    let mut bytes = [0; size_of::<usize>()];
    let is_there = aspace_copy_out(space, address(page, of), &mut bytes);
    assert!(is_there, "neighbours: self-test failed: a page is gone");
    usize::from_le_bytes(bytes)
}

/// The word of the process `of` in the page `page` of the loaded space.
fn word(page: usize, of: usize) -> usize {
    let mut bytes = [0; size_of::<usize>()];
    loop {
        let copied = user_copy_in(address(page, of), &mut bytes);
        if copied.done == bytes.len() {
            return usize::from_le_bytes(bytes);
        }
        assert!(is_user_page(copied.fault), "neighbours: self-test failed: a page is gone");
        LOOKED_AGAIN.fetch_add(1, Ordering::Relaxed);
    }
}

fn set_word(page: usize, of: usize, value: usize) {
    let bytes = value.to_le_bytes();
    loop {
        let copied = user_copy_out(address(page, of), &bytes);
        if copied.done == bytes.len() {
            return;
        }
        let owned = own_page(copied.fault);
        assert!(matches!(owned, Owned::Yes), "neighbours: self-test failed: a page is not owned");
        OWNED.fetch_add(1, Ordering::Relaxed);
    }
}
