//! The self-test of a space that two processes change at once.
//!
//! Two kernel processes have the same space loaded, on two CPUs when there are two.  In each round
//! one of them forks the space, so that each of its pages is to be copied, and then both read and
//! write the same pages.  In one round they write each page at the same time: if both copied it, what
//! one of them wrote would be lost, or the old page given up twice.  In the next, one reads each page
//! until it sees what the other writes there.  So it reads all the while that the page is moved, finds
//! none for a moment, and must look again.

use core::sync::atomic::{AtomicUsize, Ordering};

use port::arch::{
    AddrSpace, Forked, Owned, aspace_fork_pages, aspace_free, aspace_kernel, aspace_make,
    aspace_map, aspace_switch, is_user_page, own_page, splhi, splx, user_copy_in, user_copy_out,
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

/// How long one waits at most for the other, which may have no CPU: to start at the same moment, or
/// to write a page.  In nanoseconds.
const TOGETHER_NS: u64 = 100_000;

static SPACE: IrqLock<Option<AddrSpace>> = IrqLock::new("neighbours", None);

/// How far each of the two is.
static STEPS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

/// How many pages were copied or taken over, and how many reads found none and looked again.
static OWNED: AtomicUsize = AtomicUsize::new(0);
static LOOKED_AGAIN: AtomicUsize = AtomicUsize::new(0);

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
    let [owned, again] = [&OWNED, &LOOKED_AGAIN].map(|count| count.load(Ordering::Relaxed));
    port::println!("neighbours: self-test ok, {owned} pages owned, {again} reads looked again");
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
        let child = (own == 0).then(|| fork(space));
        meet();
        let status = splhi();
        aspace_switch(space);
        start_together(own, round);
        for page in 0..PAGES {
            for _ in 0..if own == 0 { 0 } else { READS } {
                let before = word(page, own);
                assert!(before == round - 1, "neighbours: self-test failed: {before} in {round}");
            }
            if own == 1 && round % 2 == 0 {
                wait_until(|| word(page, 0) == round);
            }
            set_word(page, own, round);
        }
        aspace_kernel();
        splx(status);
        meet();

        let status = splhi();
        aspace_switch(space);
        for (page, of) in (0..PAGES).flat_map(|page| [(page, 0), (page, 1)]) {
            let found = word(page, of);
            assert!(found == round, "neighbours: self-test failed: {found} left of {round}");
        }
        aspace_kernel();
        splx(status);
        meet();
        child.into_iter().for_each(aspace_free);
    }
}

/// Wait until the other is here too in this round, but not for long.
fn start_together(own: usize, round: usize) {
    static HERE: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
    HERE[own].store(round, Ordering::Release);
    wait_until(|| HERE[1 - own].load(Ordering::Acquire) >= round);
}

/// Wait until `is_done`, for [`TOGETHER_NS`] at most.
fn wait_until(is_done: impl Fn() -> bool) {
    let end = port::arch::monotonic_ns() + TOGETHER_NS;
    while !is_done() && port::arch::monotonic_ns() < end {
        core::hint::spin_loop();
    }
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
