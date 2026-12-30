//! The self-test of a space that two processes change at once.
//!
//! Two kernel processes have the same space loaded, on two CPUs when there are two.  In each round
//! the first forks the space twice, so that all pages are to be copied, and then both write them.
//! The children must have what was there before, and the space what both wrote.  The rounds are of
//! three [sorts](Sort), as a change that a CPU doesn't hear of shows only when nothing after it has
//! the CPU forget the page.  No access may fault for ever, as one does whose CPU never hears.

use core::sync::atomic::{AtomicUsize, Ordering};

use port::arch::{
    AddrSpace, Forked, Owned, aspace_copy_out, aspace_fork_pages, aspace_free, aspace_kernel,
    aspace_make, aspace_map, aspace_switch, aspace_unmap, is_user_page, own_page, splhi, splx,
    user_copy_in, user_copy_out,
};
use port::mcslock::IrqLock;
use port::mem::PAGE_SIZE_4K;
use port::proc::yield_now;
use port::segment::{Kind, Perms, UZERO};

const ROUNDS: usize = 240;

/// What a round is for.
#[derive(Clone, Copy, PartialEq)]
enum Sort {
    /// The second writes what is there already all through the forks, so that a page may be counted
    /// for the one and moved for the other at once.  Then it writes before the first does anything
    /// more.  If it still had a page as one to write, a child would see that.
    Fork,
    /// Both write at once.  If both copied a page, what one of them wrote would be lost, or the old
    /// page given up twice.
    Race,
    /// The second reads each page before the first writes it, and until it sees that.  Meanwhile
    /// the page is moved, and there is none for a moment.  Once the first has written, the second
    /// must see it, or it still reads the old page.
    Chase,
}

impl Sort {
    const fn of(round: usize) -> Sort {
        match round % 3 {
            0 => Sort::Fork,
            1 => Sort::Race,
            _ => Sort::Chase,
        }
    }
}

/// The pages of the space.
const PAGES: usize = 16;

/// How long one waits at most for the other, which may have no CPU, with interrupts masked.  In a
/// round there may be one such wait for each page.
const WAIT_NS: u64 = 100_000;

/// How often an access may fault.  Each time but a few it is for a page that is there by then.
const FAULTS: usize = 1000;

static SPACE: IrqLock<Option<AddrSpace>> = IrqLock::new("neighbours", None);

/// How far each of the two is.
static STEPS: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];

/// The last round in which the second is there, in which the space is forked, and in which the second
/// has written.
static HERE: AtomicUsize = AtomicUsize::new(0);
static FORKED: AtomicUsize = AtomicUsize::new(0);
static DONE: AtomicUsize = AtomicUsize::new(0);

/// For each page the last round in which the second has read it, and in which the first has moved it
/// and written to it after that.
static READING: [AtomicUsize; PAGES] = [const { AtomicUsize::new(0) }; PAGES];
static MOVED: [AtomicUsize; PAGES] = [const { AtomicUsize::new(0) }; PAGES];

/// How many pages were copied or taken over, and how many reads found none and looked again.
static OWNED: AtomicUsize = AtomicUsize::new(0);
static LOOKED_AGAIN: AtomicUsize = AtomicUsize::new(0);

/// How many pages were moved after the second had read them, and were right when it read them again.
static CHASED: AtomicUsize = AtomicUsize::new(0);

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
    let counts = [&OWNED, &LOOKED_AGAIN, &CHASED].map(|count| count.load(Ordering::Relaxed));
    let [owned, again, chased] = counts;
    port::println!(
        "neighbours: self-test ok, {owned} pages owned, {again} reads looked again, {chased} pages moved under a reader"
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
    let children = [make_child(), make_child()];
    children.iter().for_each(|&child| fork(space, child));
    let sort = Sort::of(round);
    let status = splhi();
    aspace_switch(space);
    FORKED.store(round, Ordering::Release);
    if sort == Sort::Fork {
        wait_until(|| DONE.load(Ordering::Acquire) >= round);
    }
    for page in 0..PAGES {
        if sort == Sort::Chase {
            wait_until(|| READING[page].load(Ordering::Acquire) >= round);
        }
        if set_word(page, 0, round) {
            MOVED[page].store(round, Ordering::Release);
        }
    }
    aspace_kernel();
    splx(status);
    Some(children)
}

/// What the second does: have all pages at hand while `space` is forked, and then write them.
fn follow(space: AddrSpace, round: usize) -> Option<[AddrSpace; 2]> {
    let sort = Sort::of(round);
    let status = splhi();
    aspace_switch(space);
    HERE.store(round, Ordering::Release);
    let is_forked = || {
        for page in 0..PAGES {
            if sort == Sort::Fork {
                set_word(page, 1, round - 1);
            } else {
                word(page, 1);
            }
        }
        FORKED.load(Ordering::Acquire) >= round
    };
    while !wait_until(is_forked) {
        aspace_kernel();
        splx(status);
        yield_now();
        splhi();
        aspace_switch(space);
    }
    if sort == Sort::Chase {
        (0..PAGES).for_each(|page| chase(space, page, round));
    }
    for page in 0..PAGES {
        set_word(page, 1, round);
    }
    DONE.store(round, Ordering::Release);
    aspace_kernel();
    splx(status);
    None
}

/// Read what the first writes in the page `page`, from before that until it is there, in each second
/// such round as a debugger does.
fn chase(space: AddrSpace, page: usize, round: usize) {
    let is_aside = round % 2 == 0;
    let read = || if is_aside { word_of(space, page, 0) } else { word(page, 0) };
    let before = read();
    READING[page].store(round, Ordering::Release);
    wait_until(|| read() == round);
    if MOVED[page].load(Ordering::Acquire) >= round {
        let found = read();
        assert!(found == round, "neighbours: self-test failed: {found} read in {round}");
        CHASED.fetch_add(usize::from(before == round - 1), Ordering::Relaxed);
    }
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

/// A new space with the tables for the pages, so that a fork to it makes none.  Else what that
/// flushes on all CPUs may take the place of a flush that the fork has left out.
fn make_child() -> AddrSpace {
    let child = aspace_make().expect("neighbours: self-test failed: no address space");
    let status = splhi();
    let has_tables = aspace_map(child, UZERO, PAGE_SIZE_4K, Perms::of(Kind::Data))
        && aspace_unmap(child, UZERO, PAGE_SIZE_4K);
    aspace_kernel();
    splx(status);
    assert!(has_tables, "neighbours: self-test failed: no page");
    child
}

/// Have `child` share each page of `space`.
fn fork(space: AddrSpace, child: AddrSpace) {
    let status = splhi();
    let mut forked = Forked::To(0);
    while let Forked::To(at) = forked {
        forked = aspace_fork_pages(space, child, at);
    }
    aspace_kernel();
    splx(status);
    assert!(forked == Forked::All, "neighbours: self-test failed: {forked:?}");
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
    for _ in 0..FAULTS {
        let copied = user_copy_in(address(page, of), &mut bytes);
        if copied.done == bytes.len() {
            return usize::from_le_bytes(bytes);
        }
        assert!(is_user_page(copied.fault), "neighbours: self-test failed: a page is gone");
        LOOKED_AGAIN.fetch_add(1, Ordering::Relaxed);
    }
    panic!("neighbours: self-test failed: a read of page {page} faults for ever");
}

/// Write that word, and say whether the page had to be the space's own first.
fn set_word(page: usize, of: usize, value: usize) -> bool {
    let bytes = value.to_le_bytes();
    for faults in 0..FAULTS {
        let copied = user_copy_out(address(page, of), &bytes);
        if copied.done == bytes.len() {
            return faults > 0;
        }
        let owned = own_page(copied.fault);
        assert!(matches!(owned, Owned::Yes), "neighbours: self-test failed: a page is not owned");
        OWNED.fetch_add(1, Ordering::Relaxed);
    }
    panic!("neighbours: self-test failed: a write of page {page} faults for ever");
}
