//! Loading an image: from files that give it in pieces, that fail, that end
//! early and that are not what they say.

use std::boxed::Box;
use std::cell::Cell;
use std::rc::Rc;
use std::vec;
use std::vec::Vec;

use super::*;
use crate::arch::{preempt_after, test_aspace_number, test_loaded_aspace};
use crate::dev::ERR_NOMEM;
use crate::elf::{MACHINE, PF_R, PF_W, PF_X};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::proc::text::offered_for_test;
use crate::segment::{Kind, MAX_SEGMENTS, Segment, USTACK_SIZE, USTKTOP, UZERO};
use crate::syscall::IOUNIT;
use crate::testalloc::{in_use, without_allocation};
use crate::testspace::{self, Space, with_free_pages, with_free_spaces};

/// The lengths of an ELF64 header and a program header.
const HEADER: usize = 64;
const PHDR: usize = 56;

/// A program header field's place in its entry, and the header's own fields the
/// tests spoil.
const P_OFFSET: usize = 8;
const P_VADDR: usize = 16;
const P_FILESZ: usize = 32;
const P_MEMSZ: usize = 40;
const E_ENTRY: usize = 24;
const E_PHOFF: usize = 32;
const E_PHNUM: usize = 56;

/// A segment of a made-up program: its flags, its address, the bytes of it the
/// file holds and its size in memory.
pub(crate) type Part = (u32, usize, usize, usize);

/// Byte `i` of segment `part` in the file.
fn byte(part: usize, i: usize) -> u8 {
    (i % 251 + i / PAGE + part) as u8
}

/// The file bytes of segment `part`, which are `len`.
pub(crate) fn part_bytes(part: usize, len: usize) -> Vec<u8> {
    (0..len).map(|i| byte(part, i)).collect()
}

/// A program for this machine with the segments `parts`, which enters at
/// `entry`: the header, `gap` bytes, the program headers and the segments' bytes
/// one after another.
pub(crate) fn program(entry: usize, gap: usize, parts: &[Part]) -> Vec<u8> {
    let table = HEADER + gap;
    let mut file = vec![0; table + parts.len() * PHDR];
    file[..6].copy_from_slice(b"\x7fELF\x02\x01");
    file[16..18].copy_from_slice(&2u16.to_le_bytes());
    file[18..20].copy_from_slice(&MACHINE.to_le_bytes());
    put(&mut file, E_ENTRY, entry);
    put(&mut file, E_PHOFF, table);
    file[54..56].copy_from_slice(&(PHDR as u16).to_le_bytes());
    file[E_PHNUM..E_PHNUM + 2].copy_from_slice(&(parts.len() as u16).to_le_bytes());
    for (i, &(flags, vaddr, file_size, mem_size)) in parts.iter().enumerate() {
        let at = table + i * PHDR;
        file[at..at + 4].copy_from_slice(&1u32.to_le_bytes());
        file[at + 4..at + 8].copy_from_slice(&flags.to_le_bytes());
        let offset = file.len();
        put(&mut file, at + P_OFFSET, offset);
        put(&mut file, at + P_VADDR, vaddr);
        put(&mut file, at + P_FILESZ, file_size);
        put(&mut file, at + P_MEMSZ, mem_size);
        file.extend(part_bytes(i, file_size));
    }
    file
}

/// Write `value` at `at` in `file` as the eight bytes of a field.
fn put(file: &mut [u8], at: usize, value: usize) {
    file[at..at + 8].copy_from_slice(&(value as u64).to_le_bytes());
}

/// Three segments whose file bytes end within a piece, at the end of a page and
/// within a page that has more memory after it.
pub(super) const PARTS: [Part; 3] = [
    (PF_R | PF_X, UZERO, 2 * IOUNIT + 100, 2 * IOUNIT + 100),
    (PF_R, UZERO + 8 * PAGE, PAGE, PAGE),
    (PF_R | PF_W, UZERO + 16 * PAGE, IOUNIT + 7, 5 * PAGE + 9),
];

/// A file whose reads give at most `most` bytes, and fail from `fails_at` on.
/// Each is made with interrupts enabled, for at most [`IOUNIT`] bytes, and lets
/// another process in before the bytes come and after.
struct Slow<'a> {
    bytes: &'a [u8],
    most: usize,
    fails_at: usize,
}

const BROKEN: &str = "the disk is broken";

const NO_PAGES: &str = "load: out of memory for pages";

impl<'a> Slow<'a> {
    fn new(bytes: &'a [u8], most: usize) -> Slow<'a> {
        Slow { bytes, most, fails_at: usize::MAX }
    }
}

impl Image for Slow<'_> {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        assert!(crate::arch::islo() && !buf.is_empty() && buf.len() <= IOUNIT);
        crate::arch::splx(crate::arch::splhi());
        let room = self.fails_at.saturating_sub(offset as usize);
        if room == 0 {
            return Err(BROKEN);
        }
        let len = buf.len().min(self.most).min(room);
        let read = self.bytes.read_at(offset, &mut buf[..len]);
        crate::arch::splx(crate::arch::splhi());
        read
    }
}

/// What a test compares of a loaded image, whose space it frees.  Which pages it got does
/// not matter.
fn taken(loaded: Loaded) -> (Vec<Segment>, usize, usize, usize, Space) {
    let mut pages = testspace::pages(test_aspace_number(loaded.space.aspace()));
    for page in pages.values_mut() {
        (page.number, page.shared) = (0, page.shared.map(|_| 0));
    }
    let what = (
        loaded.space.with_layout(|layout| layout.own().iter().copied().collect()),
        loaded.entry,
        loaded.sp,
        loaded.argc,
    );
    loaded.discard();
    (what.0, what.1, what.2, what.3, pages)
}

/// Check that `loaded` holds the bytes of `parts`, each with zeros after it to
/// the end of its last page.
pub(super) fn check_parts(loaded: &Loaded, parts: &[Part]) {
    let aspace = test_aspace_number(loaded.space.aspace());
    for (i, &(_, vaddr, file_size, mem_size)) in parts.iter().enumerate() {
        let mut bytes = part_bytes(i, file_size);
        bytes.resize(mem_size.next_multiple_of(PAGE), 0);
        assert!(testspace::bytes(aspace, vaddr, bytes.len()) == bytes, "segment {i}");
    }
}

/// Run `f` as a user process, and check that its address space is loaded after
/// it and that no other space, page or heap block is left.
pub(super) fn in_a_process(f: impl FnOnce()) {
    let _guard = lock_for_test();
    reset_for_test();
    let own = crate::arch::aspace_make().expect("a space");
    assert_eq!(kproc("other", noop, 0), 1);
    let user = uproc("user", own, Segments::new(), 0, 0, None);
    mach().current.store(user, Ordering::Relaxed);
    crate::arch::aspace_switch(own);
    let before = (testspace::usage(), in_use());
    f();
    assert_eq!((testspace::usage(), in_use()), before, "spaces and pages, heap");
    assert_eq!((testspace::shared_pages(), offered_for_test()), (0, 0), "pages of text, texts");
    assert_eq!(test_loaded_aspace(), Some(own));
    reset_for_test();
    crate::arch::aspace_free(own);
}

/// Check that a load of `image` fails with `err` and leaves nothing.
fn refused(image: &dyn Image, err: &str) {
    let own = test_loaded_aspace();
    let before = (testspace::usage(), in_use());
    assert_eq!(load_image(image, None, &[b"x"]).err(), Some(err));
    assert_eq!((testspace::usage(), in_use()), before, "spaces and pages, heap");
    assert_eq!(test_loaded_aspace(), own);
}

/// An image is loaded the same however few bytes each read gives, and wherever
/// in the file its program headers are.
#[test]
fn short_reads_load_the_same_image() {
    in_a_process(|| {
        for gap in [0, 3 * IOUNIT + 1] {
            let file = program(UZERO + 0x40, gap, &PARTS);
            let load = |image: &dyn Image| {
                let loaded = load_image(image, None, &[b"a", b"bc"]).expect("it loads");
                check_parts(&loaded, &PARTS);
                taken(loaded)
            };
            let whole = load(&&file[..]);
            assert_eq!((whole.1, whole.3), (UZERO + 0x40, 2));
            let kinds = [Kind::Text, Kind::Data, Kind::Data, Kind::Bss, Kind::Stack];
            assert!(whole.0.iter().map(|segment| segment.kind).eq(kinds));
            let sizes = [1, 7, PAGE - 1, 8168, usize::MAX];
            for &most in if cfg!(miri) { &sizes[2..4] } else { &sizes } {
                assert!(load(&Slow::new(&file, most)) == whole, "reads of {most}");
            }
        }
    });
}

/// A file that ends early or fails in the header, in the program headers, or at
/// the start, in the middle or at the last byte of any segment gives the error
/// and leaves nothing.
#[test]
fn a_file_that_ends_or_fails_leaves_nothing() {
    in_a_process(|| {
        let file = program(UZERO, 0, &PARTS);
        let mut at = HEADER + PARTS.len() * PHDR;
        let mut places = vec![0, 1, HEADER - 1, HEADER, HEADER + PHDR, at - 1];
        for (_, _, len, _) in PARTS {
            places.extend([at, at + 1, at + len / 2, at + len - 1]);
            at += len;
        }
        assert_eq!(at, file.len());
        for place in places {
            for most in [PAGE - 1, usize::MAX] {
                refused(&Slow::new(&file[..place], most), ERR_CUT_SHORT);
                refused(&Slow { fails_at: place, ..Slow::new(&file, most) }, BROKEN);
            }
        }
    });
}

/// A load takes as many arguments as have room for their pairs, and one that is longer than the
/// buffer.  They need no more allocations than none do, and the process keeps the start of them.
#[test]
fn many_arguments_need_no_more_of_the_heap() {
    in_a_process(|| {
        let file = program(UZERO, 0, &PARTS);
        let image = Slow::new(&file, usize::MAX);
        let most = ARGS_MAX / PAIR_LEN;
        let long: Vec<u8> = (0..ARGS_MAX - 2 * PAIR_LEN).map(|i| b'a' + (i % 23) as u8).collect();
        let many = vec![&b""[..]; most + 1];
        let long_and_more = [&long[..], b"x"];
        let cases = [&many[..most], &[&long[1..], b"x"], &many[..1]];
        for args in if cfg!(miri) { &cases[1..2] } else { &cases[..] } {
            let loaded = without_allocation(5, || load_image(&image, None, args));
            let loaded = loaded.expect("the same five allocations");
            let aspace = test_aspace_number(loaded.space.aspace());
            assert_eq!((loaded.argc, loaded.sp % 16), (args.len(), 0));
            assert!(loaded.sp >= USTKTOP - ARGS_MAX);
            for (i, arg) in args.iter().enumerate().rev().take(3) {
                let pair = testspace::bytes(aspace, loaded.argv + i * PAIR_LEN, PAIR_LEN);
                let word = |at: usize| {
                    usize::from_le_bytes(pair[at..at + 8].try_into().expect("eight bytes"))
                };
                assert!(testspace::bytes(aspace, word(0), word(8)) == **arg, "argument {i}");
            }
            assert_eq!(loaded.args.as_bytes(), Args::join(args).as_bytes());
            taken(loaded);
        }
        for shift in 0..if cfg!(miri) { 0 } else { 11 } {
            let text = "x".repeat(shift) + &"a\u{e9}\u{20ac}\u{1f600}b".repeat(20);
            for args in [&[text.as_bytes(), b"yz"][..], &[b"n", text.as_bytes(), b"yz"]] {
                let loaded = load_image(&image, None, args).expect("it loads");
                assert_eq!(loaded.args.as_bytes(), Args::join(args).as_bytes(), "{shift}");
                taken(loaded);
            }
        }
        for args in [&many[..], &long_and_more] {
            assert_eq!(load_image(&image, None, args).err(), Some(ERR_MANYARGS));
        }
    });
}

/// Whichever page or heap allocation a load finds no memory for, nothing is left.
#[test]
fn a_load_without_memory_leaves_nothing() {
    in_a_process(|| {
        let file = program(UZERO, 0, &PARTS);
        let image = Slow::new(&file, usize::MAX);
        with_free_spaces(0, || refused(&image, "load: cannot make the address space"));
        for failing in 0..5 {
            without_allocation(failing, || refused(&image, ERR_NOMEM));
        }
        let loaded = without_allocation(5, || load_image(&image, None, &[]));
        let needed =
            taken(loaded.expect("a buffer, a text, a list of pages that grows, a space")).4.len();
        assert_eq!(needed, 5 + 1 + 6 + USTACK_SIZE / PAGE);
        for n in (0..14).chain([needed - 1, needed]) {
            with_free_pages(n, || refused(&image, if n < 5 { ERR_NOMEM } else { NO_PAGES }));
        }
        let loaded = with_free_pages(needed + 1, || load_image(&image, None, &[]));
        taken(loaded.expect("enough pages"));
    });
}

/// A header that asks for what no program may have is refused before the file is
/// read any further.
#[test]
fn a_bad_header_is_refused() {
    in_a_process(|| {
        let good = program(UZERO, 0, &PARTS);
        let phdr = |i: usize, field: usize| HEADER + i * PHDR + field;
        let cases = [
            (E_PHOFF, usize::MAX, "elf: program headers wrap"),
            (E_PHOFF, usize::MAX - 3 * PHDR, ERR_CUT_SHORT),
            (E_PHOFF, good.len(), ERR_CUT_SHORT),
            (phdr(0, P_OFFSET), usize::MAX, "elf: segment file range wraps"),
            (phdr(1, P_OFFSET), good.len(), ERR_CUT_SHORT),
            (phdr(1, P_OFFSET), 1 << 63, ERR_CUT_SHORT),
            (phdr(1, P_VADDR), usize::MAX, "elf: segment range wraps"),
            (phdr(1, P_VADDR), USTKTOP, "elf: segment outside the user range"),
            (phdr(1, P_VADDR), 0, "elf: segment outside the user range"),
            (phdr(1, P_VADDR), UZERO - PAGE, "elf: segment outside the user range"),
            (phdr(1, P_VADDR), USTKTOP - PAGE, "load: a segment overlaps the stack"),
            (
                phdr(1, P_VADDR),
                USTKTOP - USTACK_SIZE - PAGE + 1,
                "load: a segment does not start at a page",
            ),
            (phdr(1, P_VADDR), UZERO + 8 * PAGE + 1, "load: a segment does not start at a page"),
            (E_ENTRY, UZERO + 8 * PAGE, "elf: entry outside the text"),
            (phdr(1, P_VADDR), UZERO + PAGE, "elf: segments overlap"),
            (phdr(1, P_FILESZ), PAGE + 1, "elf: segment file size exceeds memory size"),
            (phdr(1, P_FILESZ), usize::MAX, "elf: segment file size exceeds memory size"),
            (phdr(2, P_MEMSZ), usize::MAX, "elf: segment range wraps"),
        ];
        for (at, value, err) in cases {
            let mut file = good.clone();
            put(&mut file, at, value);
            refused(&&file[..], err);
        }
        let mut many = good.clone();
        many[E_PHNUM..E_PHNUM + 2].copy_from_slice(&u16::MAX.to_le_bytes());
        refused(&&many[..], "elf: too many program headers");

        let mut huge = good.clone();
        put(&mut huge, phdr(2, P_MEMSZ), USTKTOP / 2);
        with_free_pages(1000, || refused(&&huge[..], NO_PAGES));
    });
}

/// The loads must leave slots for the segment of `brk`, when there is data, and
/// for the stack, and that is known before a space is made.
#[test]
fn the_segments_must_fit_beside_the_stack() {
    in_a_process(|| {
        let parts = |n: usize, flags: u32| -> Vec<Part> {
            let part = |i| (if i == 0 { PF_X } else { flags }, UZERO + i * PAGE, 1, 1);
            (0..n).map(part).collect()
        };
        for (flags, most) in [(PF_X, MAX_SEGMENTS - 1), (PF_R, MAX_SEGMENTS - 2)] {
            let file = program(UZERO, 0, &parts(most, flags));
            taken(load_image(&&file[..], None, &[]).expect("it fits"));
            let file = program(UZERO, 0, &parts(most + 1, flags));
            let err = "load: too many segments beside the stack";
            with_free_spaces(0, || refused(&&file[..], err));
        }
        let to_stack = USTKTOP - USTACK_SIZE - PAGE;
        let file = program(UZERO, 0, &[(PF_X, UZERO, 1, 1), (PF_W, to_stack, 1, PAGE)]);
        taken(load_image(&&file[..], None, &[]).expect("it fits"));
        let file = program(UZERO, 0, &[(PF_X, UZERO, 1, 1), (PF_W, to_stack, 1, PAGE + 1)]);
        with_free_spaces(0, || refused(&&file[..], "load: a segment overlaps the stack"));
    });
}

/// A read that says it gave more than was asked for is an error, in the headers
/// and in a segment.
#[test]
fn a_read_that_gives_too_much_is_refused() {
    struct Liar<'a>(&'a [u8], u64);
    impl Image for Liar<'_> {
        fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
            let n = self.0.read_at(offset, buf)?;
            Ok(if offset >= self.1 { buf.len() + 1 } else { n })
        }
    }
    in_a_process(|| {
        let file = program(UZERO, 0, &PARTS);
        for from in [0, HEADER, HEADER + PARTS.len() * PHDR, file.len() - 7] {
            refused(&Liar(&file, from as u64), "load: a read gave more than was asked for");
        }
    });
}

/// Pages are mapped only as their bytes come, however much a segment says it
/// holds, and never many at once.
#[test]
#[cfg_attr(miri, ignore = "thousands of page mappings take too long")]
fn pages_are_mapped_as_the_bytes_come() {
    struct Watched<'a>(&'a [u8]);
    impl Image for Watched<'_> {
        fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
            let taken = (testspace::usage().1 + testspace::shared_pages()) * PAGE;
            assert!(taken as u64 <= offset, "{taken} bytes taken at {offset}");
            self.0.read_at(offset, buf)
        }
    }
    in_a_process(|| {
        let huge = [(PF_X, UZERO, 1 << 38, 1 << 38)];
        let mut file = program(UZERO, 0, &[(PF_X, UZERO, 20 * PAGE, 20 * PAGE)]);
        put(&mut file, HEADER + P_FILESZ, huge[0].2);
        put(&mut file, HEADER + P_MEMSZ, huge[0].3);
        with_free_pages(1000, || refused(&Watched(&file), ERR_CUT_SHORT));

        let file = program(UZERO, 0, &[(PF_X, UZERO, 1, 1000 * PAGE)]);
        let me = mach().current.load(Ordering::Relaxed);
        let mut seen = 0;
        for after in 0.. {
            let count = Rc::new(Cell::new(0));
            let at = Rc::clone(&count);
            let look = move || at.set(testspace::usage().1);
            let (loaded, cut_in) = preempt_after(after, look, || load_image(&&file[..], None, &[]));
            taken(loaded.expect("it loads"));
            if !cut_in {
                break;
            }
            assert!(count.get() <= seen + 64, "{seen} pages, then {}", count.get());
            seen = seen.max(count.get());
        }
        assert_eq!(seen, 1000 + USTACK_SIZE / PAGE);
        assert_eq!(mach().current.load(Ordering::Relaxed), me);
    });
}

/// A program is not refused for its size.
#[test]
fn a_large_program_loads() {
    in_a_process(|| {
        let unit = if cfg!(miri) { PAGE } else { 1 << 20 };
        let parts =
            [(PF_R | PF_X, UZERO, 5 * unit, 5 * unit), (PF_R | PF_W, 6 << 20, unit + 5, 2 * unit)];
        let file = program(UZERO, 0, &parts);
        let loaded = load_image(&Slow::new(&file, 8168), None, &[]).expect("it loads");
        check_parts(&loaded, &parts);
        taken(loaded);
    });
}

/// Another process loads another image, start to end, wherever it can cut into a
/// load, which includes every read: neither waits for the other or sees its
/// bytes.
#[test]
fn two_loads_do_not_meet() {
    std::thread_local! {
        static OTHER: Cell<Option<Loaded>> = const { Cell::new(None) };
    }
    const OTHERS: [Part; 2] = [
        (PF_R | PF_W, UZERO, 3 * PAGE, 3 * PAGE),
        (PF_R | PF_X, UZERO + 9 * PAGE, IOUNIT + 1, 3 * PAGE),
    ];
    in_a_process(|| {
        let file = program(UZERO + 0x10, 0, &PARTS);
        let me = mach().current.load(Ordering::Relaxed);
        for after in (0..).step_by(if cfg!(miri) { 40 } else { 1 }) {
            let other = Box::new(move || {
                mach().current.store(1, Ordering::Relaxed);
                let theirs = program(UZERO + 9 * PAGE, 0, &OTHERS);
                let loaded = load_image(&Slow::new(&theirs, 1000), None, &[b"b"]);
                OTHER.set(Some(loaded.expect("the other loads")));
                mach().current.store(me, Ordering::Relaxed);
            });
            let load = || load_image(&Slow::new(&file, usize::MAX), None, &[b"a"]);
            let (mine, cut_in) = preempt_after(after, other, load);
            let (mine, theirs) = (mine.expect("it loads"), OTHER.take().expect("it ran"));
            assert_eq!((mine.entry, theirs.entry), (UZERO + 0x10, UZERO + 9 * PAGE));
            check_parts(&mine, &PARTS);
            check_parts(&theirs, &OTHERS);
            taken(mine);
            taken(theirs);
            if !cut_in {
                assert!(after > 8, "hardly a place to cut in");
                break;
            }
        }
    });
}
