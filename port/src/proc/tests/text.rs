//! The text that processes of one program share: what a load takes from another, what it
//! offers, and who gives it back, wherever one process cuts into another.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::vec::Vec;

use super::load::{PARTS, Part, in_a_process, part_bytes, program};
use super::*;
use crate::arch::{preempt_after, splhi, splx, test_aspace_number};
use crate::chan::{Place, Qid};
use crate::elf::{Load, PF_R, PF_W, PF_X};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::proc::text::{Edition, Hold, NTEXT, offered_for_test};
use crate::segment::{Kind, Perms, UZERO};
use crate::syscall::IOUNIT;
use crate::testalloc::without_allocation;
use crate::testspace::{self, shared_pages, with_free_pages, with_free_spaces};

/// The pages of the text of [`PARTS`].
const TEXT_PAGES: usize = PARTS[0].3.div_ceil(PAGE);

/// Where in the file the text and the data of [`PARTS`] start.
const TEXT_AT: u64 = 64 + 3 * 56;
const DATA_AT: u64 = TEXT_AT + PARTS[0].2 as u64;

/// The step between the places where another process cuts in.
const STEP: usize = if cfg!(miri) { 13 } else { 1 };

/// A file that others may change, whose version counts the changes.  Another process may come
/// in before and after each read and each look at the version.
struct File {
    path: u64,
    version: Cell<Option<u32>>,
    bytes: RefCell<Vec<u8>>,
    /// The reads of the text there were.
    text_reads: Cell<usize>,
}

impl File {
    fn new(path: u64, version: Option<u32>, bytes: Vec<u8>) -> Rc<File> {
        let (version, bytes) = (Cell::new(version), RefCell::new(bytes));
        Rc::new(File { path, version, bytes, text_reads: Cell::new(0) })
    }

    /// The program of [`PARTS`], with `seed` added to each byte of its segments.
    fn seeded(path: u64, seed: u8) -> Rc<File> {
        File::new(path, Some(1), seeded(seed))
    }

    /// Make this the program with `seed`, as a write does.
    fn write(&self, seed: u8) {
        *self.bytes.borrow_mut() = seeded(seed);
        self.version.set(self.version.get().map(|version| version + 1));
    }

    fn load(&self) -> crate::Result<Loaded> {
        load_image(self, self.edition(), &[b"x"])
    }
}

impl Image for File {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        splx(splhi());
        let is_text = (TEXT_AT..DATA_AT).contains(&offset);
        self.text_reads.update(|reads| reads + usize::from(is_text));
        let read = (&self.bytes.borrow()[..]).read_at(offset, buf);
        splx(splhi());
        read
    }

    fn edition(&self) -> Option<Edition> {
        splx(splhi());
        let qid = Qid { path: self.path, version: 0, ty: 0 };
        let place = Place { dev: crate::dev::COUNTING, instance: 0, qid };
        let edition = self.version.get().map(|version| Edition { place, version });
        splx(splhi());
        edition
    }
}

/// The file of the program with `seed`.
fn seeded(seed: u8) -> Vec<u8> {
    let mut file = program(UZERO, 0, &PARTS);
    file[TEXT_AT as usize..].iter_mut().for_each(|byte| *byte = byte.wrapping_add(seed));
    file
}

/// The seed that all bytes of the segment `part` of `loaded` have, or `None` when they
/// don't have one.
fn seed_of(loaded: &Loaded, part: usize) -> Option<u8> {
    let (_, vaddr, len, _) = PARTS[part];
    let bytes = testspace::bytes(test_aspace_number(loaded.space.aspace()), vaddr, len);
    let want = part_bytes(part, len);
    let seed = bytes[0].wrapping_sub(want[0]);
    let has_seed = |(byte, want): (&u8, &u8)| *byte == want.wrapping_add(seed);
    bytes.iter().zip(&want).all(has_seed).then_some(seed)
}

/// The seeds of all segments of `loaded`.
fn seeds(loaded: &Loaded) -> [Option<u8>; 3] {
    [0, 1, 2].map(|part| seed_of(loaded, part))
}

/// The pages that hold the text of `loaded`.
fn text_of(loaded: &Loaded) -> Vec<u64> {
    let pages = testspace::pages(test_aspace_number(loaded.space.aspace()));
    let text = pages.range(UZERO..UZERO + TEXT_PAGES * PAGE);
    let pages: Vec<u64> = text.map(|(_, page)| page.shared.expect("text is shared")).collect();
    assert_eq!(pages.len(), TEXT_PAGES);
    pages
}

/// Another process with the pid 1, which [`in_a_process`] made, runs `f`.
fn as_another(f: impl FnOnce()) {
    let me = mach().current.swap(1, Ordering::Relaxed);
    f();
    mach().current.store(me, Ordering::Relaxed);
}

/// The second load of a file reads all but the text, and has the pages of the first, which
/// stay until both are gone, whichever goes first.
#[test]
fn a_second_load_takes_the_text_of_the_first() {
    in_a_process(|| {
        for first_goes_first in [true, false] {
            let file = File::seeded(1, 3);
            let first = file.load().expect("it loads");
            assert!(file.text_reads.take() > 1);
            let second = file.load().expect("it loads");
            assert_eq!(file.text_reads.take(), 0);
            assert_eq!([seeds(&first), seeds(&second)], [[Some(3); 3]; 2]);
            assert_eq!(text_of(&first), text_of(&second));
            assert_eq!((shared_pages(), offered_for_test()), (TEXT_PAGES, 1));

            let (one, other) = if first_goes_first { (first, second) } else { (second, first) };
            one.discard();
            assert_eq!((seeds(&other), offered_for_test()), ([Some(3); 3], 1));
            other.discard();
            assert_eq!((shared_pages(), offered_for_test()), (0, 0));
        }
    });
}

/// A file that was written, or removed and made again, gives its new text, while a process
/// goes on with the old one.  Each is there for others, by the file as it was.
#[test]
fn a_new_version_is_another_text() {
    in_a_process(|| {
        let file = File::seeded(1, 0);
        let old = file.load().expect("it loads");
        file.write(1);
        let new = file.load().expect("it loads");
        let again = File::seeded(2, 2);
        let made_again = again.load().expect("it loads");
        for (loaded, seed) in [(&old, 0), (&new, 1), (&made_again, 2)] {
            assert_eq!(seeds(loaded), [Some(seed); 3]);
        }
        assert_eq!((shared_pages(), offered_for_test()), (3 * TEXT_PAGES, 3));
        [old, new, made_again].into_iter().for_each(Loaded::discard);
    });
}

/// A file that has no version is read by every load, and the text is nobody else's.
#[test]
fn a_file_without_a_version_is_not_shared() {
    in_a_process(|| {
        let file = File::new(1, None, seeded(0));
        let loads = [(); 2].map(|_| file.load().expect("it loads"));
        assert_ne!(text_of(&loads[0]), text_of(&loads[1]));
        assert_eq!((shared_pages(), offered_for_test()), (2 * TEXT_PAGES, 0));
        loads.into_iter().for_each(Loaded::discard);
    });
}

/// A text is not taken for headers that differ in any way from those it was read by, though
/// file and version are the same.
#[test]
fn other_headers_get_another_text() {
    in_a_process(|| {
        let file = File::seeded(1, 0);
        let first = file.load().expect("it loads");
        let (flags, vaddr, file_size, mem_size) = PARTS[0];
        let others = [
            (flags, vaddr, file_size - 1, mem_size),
            (flags, vaddr, file_size, mem_size + 1),
            (flags, vaddr, file_size, mem_size + PAGE),
            (flags & !PF_R, vaddr, file_size, mem_size),
            (flags, vaddr + PAGE, file_size, mem_size),
        ];
        for (gap, text) in others.map(|text| (0, text)).into_iter().chain([(8, PARTS[0])]) {
            let parts = [text, PARTS[1], PARTS[2]];
            *file.bytes.borrow_mut() = program(UZERO + PAGE, gap, &parts);
            let other = file.load().expect("it loads");
            super::load::check_parts(&other, &parts);
            assert_eq!(offered_for_test(), 2);
            other.discard();
        }
        first.discard();
    });
}

/// Segments that no process may execute are never shared, and of two that execute both are.
#[test]
fn all_that_executes_is_shared_and_nothing_else() {
    const TWO: [Part; 4] = [
        (PF_R, UZERO, PAGE, PAGE),
        (PF_X, UZERO + PAGE, PAGE + 1, 3 * PAGE),
        (PF_R | PF_W, UZERO + 8 * PAGE, PAGE, PAGE),
        (PF_R | PF_X, UZERO + 9 * PAGE, 10, 10),
    ];
    in_a_process(|| {
        let file = File::new(1, Some(1), program(UZERO + PAGE, 0, &TWO));
        let loads = [(); 2].map(|_| file.load().expect("it loads"));
        for loaded in &loads {
            super::load::check_parts(loaded, &TWO);
            for page in testspace::pages(test_aspace_number(loaded.space.aspace())).values() {
                assert_eq!(page.shared.is_some(), page.perms.exec);
                assert_ne!(page.perms.write, page.perms.exec);
            }
        }
        assert_eq!(shared_pages(), 4);
        loads.into_iter().for_each(Loaded::discard);
    });
}

/// The file changes wherever that can cut into a load that finds no text.  Whatever the
/// load itself got, a text that mixes two versions is not there for others, and the next
/// load gets the new one whole.
#[test]
fn a_change_during_a_first_load_offers_no_mixture() {
    in_a_process(|| {
        let mut mixed = 0;
        for after in (0..).step_by(STEP) {
            let file = File::seeded(1, 0);
            let writer = Rc::clone(&file);
            let (loaded, cut_in) = preempt_after(after, move || writer.write(1), || file.load());
            let loaded = loaded.expect("it loads");
            let text = seed_of(&loaded, 0);
            if text.is_none() {
                mixed += 1;
                assert_eq!(offered_for_test(), 0);
            }
            let next = file.load().expect("it loads");
            assert_eq!(seeds(&next), [Some(1); 3], "after {after}, a first text of {text:?}");
            next.discard();
            loaded.discard();
            if !cut_in {
                assert!(mixed > 0, "no text was cut");
                break;
            }
        }
    });
}

/// The file changes wherever that can cut into a load that takes the text of a process.  The
/// load has one version whole, text and data, or fails and says why.
#[test]
fn a_change_during_a_second_load_is_seen() {
    in_a_process(|| {
        let mut changed = 0;
        for after in (0..).step_by(STEP) {
            let file = File::seeded(1, 0);
            let first = file.load().expect("it loads");
            let writer = Rc::clone(&file);
            let (loaded, cut_in) = preempt_after(after, move || writer.write(1), || file.load());
            match loaded {
                Ok(loaded) => {
                    let seeds = seeds(&loaded);
                    assert!(seeds == [Some(0); 3] || seeds == [Some(1); 3], "{after}: {seeds:?}");
                    loaded.discard();
                }
                Err(err) => {
                    assert_eq!(err, ERR_CHANGED);
                    changed += 1;
                }
            }
            assert_eq!((seeds(&first), offered_for_test()), ([Some(0); 3], 1));
            first.discard();
            if !cut_in {
                assert!(changed > 1, "hardly a change was seen");
                break;
            }
        }
    });
}

std::thread_local! {
    static OTHER: Cell<Option<Loaded>> = const { Cell::new(None) };
}

/// Another process loads the same file, start to end, wherever it can cut into a load, and
/// goes on running it or ends at once.  Neither waits, each has the program whole, and when
/// both run there is one text.
#[test]
fn two_loads_of_one_file_end_with_one_text() {
    in_a_process(|| {
        for ends in [false, true] {
            for after in (0..).step_by(STEP) {
                let file = File::seeded(1, 5);
                let theirs = Rc::clone(&file);
                let other = move || {
                    as_another(|| {
                        let loaded = theirs.load().expect("the other loads");
                        assert_eq!(seeds(&loaded), [Some(5); 3]);
                        if ends {
                            loaded.discard();
                        } else {
                            OTHER.set(Some(loaded));
                        }
                    })
                };
                let (mine, cut_in) = preempt_after(after, other, || file.load());
                let mine = mine.expect("it loads");
                assert_eq!(seeds(&mine), [Some(5); 3]);
                assert_eq!((shared_pages(), offered_for_test()), (TEXT_PAGES, 1));
                if let Some(theirs) = OTHER.take() {
                    assert_eq!(text_of(&mine), text_of(&theirs));
                    theirs.discard();
                }
                mine.discard();
                if !cut_in {
                    assert!(after > 8, "hardly a place to cut in");
                    break;
                }
            }
        }
    });
}

/// The last process that runs a program ends wherever that can cut into a load of it, and a
/// load comes wherever it can cut into that end.  The load has the program whole, and its
/// text is there for others.
#[test]
fn the_last_process_ends_while_another_loads() {
    in_a_process(|| {
        for loads_first in [true, false] {
            for after in (0..).step_by(STEP) {
                let file = File::seeded(1, 7);
                let last = file.load().expect("it loads");
                let theirs = Rc::clone(&file);
                let load = move || as_another(|| OTHER.set(theirs.load().ok()));
                let (loaded, cut_in) = if loads_first {
                    preempt_after(after, move || last.discard(), || file.load().ok())
                } else {
                    let ((), cut_in) = preempt_after(after, load, || last.discard());
                    (OTHER.take(), cut_in)
                };
                let loaded = loaded.expect("it loads");
                assert_eq!(seeds(&loaded), [Some(7); 3]);
                assert_eq!((shared_pages(), offered_for_test()), (TEXT_PAGES, 1));
                loaded.discard();
                assert_eq!((shared_pages(), offered_for_test()), (0, 0));
                if !cut_in {
                    assert!(after > if loads_first { 8 } else { 1 }, "hardly a place to cut in");
                    break;
                }
            }
        }
    });
}

/// A load that fails, for want of a page, an allocation or a space, whichever it is, keeps no
/// hold on the text it took, and offers none it read.
#[test]
fn a_load_that_fails_lets_go_of_the_text() {
    in_a_process(|| {
        for is_running in [false, true] {
            let file = File::seeded(1, 0);
            let running = is_running.then(|| file.load().expect("it loads"));
            let before = (testspace::usage(), shared_pages(), offered_for_test());
            let fails = || {
                let failed = file.load().map(Loaded::discard).is_err();
                assert_eq!((testspace::usage(), shared_pages(), offered_for_test()), before);
                failed
            };
            assert!(with_free_spaces(0, fails));
            let data = 1 + 6 + crate::segment::USTACK_SIZE / PAGE;
            let needed = data + 1 + if is_running { 0 } else { TEXT_PAGES };
            let few = if cfg!(miri) { TEXT_PAGES - 1..TEXT_PAGES + 1 } else { 0..14 };
            for n in few.chain([needed - 1]) {
                assert!(with_free_pages(n, fails));
            }
            assert!(!with_free_pages(needed, fails));
            let allocations = (0..).take_while(|&n| without_allocation(n, fails)).count();
            assert_eq!(allocations, if is_running { 2 } else { 5 });
            running.into_iter().for_each(Loaded::discard);
        }
    });
}

/// A segment of one byte.
const ONE: Load = Load { vaddr: UZERO, mem_size: 1, offset: 0, file_size: 1, flags: PF_X };

/// When the table is full a text is not shared, and is the one its process runs.  A place is
/// free again when a text goes.
#[test]
fn a_full_table_shares_no_more() {
    in_a_process(|| {
        let read = |path| {
            let file = File::new(path, Some(1), std::vec![path as u8]);
            let edition = file.edition();
            let hold = Hold::read(&*file, edition, &[ONE], &mut [0; IOUNIT]).expect("it reads");
            (hold.offer(), edition.expect("it has a version"))
        };
        let mut held: Vec<_> = (0..NTEXT as u64).map(read).collect();
        assert_eq!(offered_for_test(), NTEXT);
        assert!(held.iter().all(|(_, edition)| Hold::find(*edition, &[ONE]).is_some()));
        let (over, edition) = read(1000);
        assert!(Hold::find(edition, &[ONE]).is_none());
        drop(over);
        assert_eq!((shared_pages(), offered_for_test()), (NTEXT, NTEXT));
        held.pop();
        let (next, edition) = read(1000);
        assert!(Hold::find(edition, &[ONE]).is_some());
        drop((next, held));
    });
}

/// Two holds, the only ones on a text, drop at once on two CPUs.  One of them is the last,
/// and the text is gone.
#[test]
fn two_holds_that_drop_at_once_leave_nothing() {
    let _guard = lock_for_test();
    let empty = Load { mem_size: 0, file_size: 0, ..ONE };
    let file = File::new(1, Some(1), Vec::new());
    let edition = file.edition();
    let together = std::sync::Barrier::new(2);
    let given = std::sync::Mutex::new(None);
    let rounds = if cfg!(miri) { 20 } else { 5_000 };
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for _ in 0..rounds {
                together.wait();
                let hold: Option<Hold> = given.lock().unwrap().take();
                together.wait();
                drop(hold);
                together.wait();
            }
        });
        let mut left = 0;
        for _ in 0..rounds {
            let hold = Hold::read(&*file, edition, &[empty], &mut []).expect("there is memory");
            let hold = hold.offer();
            *given.lock().unwrap() = Some(hold.clone());
            together.wait();
            together.wait();
            drop(hold);
            together.wait();
            left += offered_for_test();
        }
        assert_eq!(left, 0, "texts that nobody has");
    });
}

/// A text of two segments, the second of which finds a page mapped where it goes, is not
/// mapped at all.
#[test]
fn a_text_that_does_not_fit_is_not_mapped() {
    in_a_process(|| {
        let loads = [ONE, Load { vaddr: UZERO + PAGE, ..ONE }];
        let hold = Hold::read(&&b"x"[..], None, &loads, &mut [0; 1]).expect("it reads");
        let aspace = crate::arch::aspace_make().expect("a space");
        let data = Perms::of(Kind::Data);
        assert!(crate::arch::aspace_map(aspace, UZERO + PAGE, PAGE, data));
        assert!(!hold.map(aspace));
        let pages = testspace::pages(test_aspace_number(aspace));
        assert!(pages.keys().eq([&(UZERO + PAGE)]));
        discard_aspace(aspace);
        drop(hold);
    });
}

/// Threads take, clone and drop holds on one text at once, as CPUs do.  While one has a
/// hold it finds its own text and no other, and at the end nothing is left.
#[test]
fn the_last_hold_is_the_last_on_many_cpus() {
    let _guard = lock_for_test();
    let empty = Load { mem_size: 0, file_size: 0, ..ONE };
    let turn = || {
        let file = File::new(1, Some(1), Vec::new());
        let edition = file.edition().expect("it has a version");
        for _ in 0..if cfg!(miri) { 50 } else { 20_000 } {
            let find = || Hold::find(edition, &[empty]);
            let hold = find().unwrap_or_else(|| {
                let read = Hold::read(&*file, Some(edition), &[empty], &mut []);
                read.expect("there is memory").offer()
            });
            let copy = hold.clone();
            drop(hold);
            assert!(find().is_some_and(|found| found.is_one_with(&copy)), "it is gone");
        }
    };
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(turn);
        }
    });
    assert_eq!(offered_for_test(), 0);
}
