//! The records of crashes, from the fault to what `/proc/crash` reads as.

use super::notes::{HANDLER, call, dies, go_back, handle, note, noted_call, program_in, start};
use super::*;
use crate::arch::{TestFrame, preempt_after};
use crate::chan::{Chan, Place, Qid};
use crate::dev::ERR_BADARG;
use crate::devproc::ERR_BADCTL;
use crate::proc::crash::{NCRASH, NFRAME, clear};
use crate::proc::text::Edition;
use crate::proc::{DEATH_REASON_LEN, DeathReason, Pid, set_segments_for_test, user_faulted};
use crate::segment::{Kind, Perms, Segment, Segments};
use crate::testalloc::with_allocations;
use alloc::sync::Arc;
use std::cell::Cell;
use std::format;
use std::rc::Rc;
use std::string::ToString;
use std::vec::Vec;

const WORD: usize = size_of::<usize>();

/// The memory of the program, of which `STACK` bytes from `BELOW` on are its stack.
const LEN: usize = 4096;
const BELOW: usize = 1024;
const STACK: usize = 2048;

/// Run a new process whose stack is the middle of `page`, with other memory below and above it.
fn start_with_stack(page: &mut UserPage) -> Pid {
    let me = start(page);
    let base = page.as_ptr() as usize;
    let mut segments = Segments::new();
    for (kind, from, to) in [
        (Kind::Data, 0, BELOW),
        (Kind::Stack, BELOW, BELOW + STACK),
        (Kind::Bss, BELOW + STACK, LEN),
    ] {
        segments.push(Segment::new(kind, base + from, base + to, Perms::of(kind))).expect("room");
    }
    set_segments_for_test(segments);
    clear();
    me
}

/// The address that is `offset` bytes above the bottom of the stack.
fn on_stack(page: &UserPage, offset: usize) -> usize {
    page.as_ptr() as usize + BELOW + offset
}

/// Put a frame record at the address `at`, which is in `page`.
fn put(page: &mut UserPage, at: usize, next: usize, back: usize) {
    let from = at - page.as_ptr() as usize;
    page[from..from + WORD].copy_from_slice(&next.to_ne_bytes());
    page[from + WORD..from + 2 * WORD].copy_from_slice(&back.to_ne_bytes());
}

/// End the running process by a fault in `frame`.
fn fault(frame: &mut TestFrame, why: &str) {
    let reason = DeathReason::from_bytes(why.as_bytes());
    assert_eq!(dies(|| user_faulted(reason, handle(frame))), why);
}

/// A program at `pc` whose newest frame record is at `fp`.
fn frame_at(page: &mut UserPage, pc: u64, fp: usize) -> TestFrame {
    let mut frame = program_in(page);
    (frame.pc, frame.regs[29], frame.regs[30]) = (pc, fp as u64, 0x2222);
    frame
}

fn open_crashes(mode: u64) -> Arc<Chan> {
    let ns = crate::namespace::boot().expect("there is memory");
    let chan = crate::namespace::lookup(&ns, b"/proc/crash", true).expect("it is there");
    crate::dev::open(chan, mode).expect("it opens")
}

/// What `/proc/crash` reads as, in pieces of `len` bytes.
fn crashes_by(len: usize) -> String {
    let (chan, mut text) = (open_crashes(OREAD), Vec::new());
    let mut buf = alloc::vec![0; len];
    loop {
        match crate::dev::read(&chan, text.len() as u64, &mut buf).expect("it reads") {
            0 => return String::from_utf8(text).expect("text"),
            n => text.extend_from_slice(&buf[..n]),
        }
    }
}

fn crashes() -> String {
    crashes_by(IOUNIT)
}

/// The return addresses that the walk from `fp` finds, in a new process.
fn walked(page: &mut UserPage, fp: usize) -> Vec<usize> {
    start_with_stack(page);
    fault(&mut frame_at(page, 0x1111, fp), "why");
    let all = crashes();
    let found = all.lines().filter_map(|line| line.strip_prefix("at 0x"));
    found.map(|at| usize::from_str_radix(at, 16).expect("a number")).collect()
}

/// A record says who crashed, why and where, with the callers from the frame records, and
/// nothing had to be allocated for it.
#[test]
fn a_record_has_the_callers() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    let me = start_with_stack(&mut page);
    let [first, second, last] = [64, 96, 512].map(|offset| on_stack(&page, offset));
    put(&mut page, first, second, 0xaaa1);
    put(&mut page, second, last, 0xaaa2);
    put(&mut page, last, 0, 0);
    let mut frame = frame_at(&mut page, 0x1111, first);
    let reason = DeathReason::from_bytes(b"fault: test");
    let frame = handle(&mut frame);
    with_allocations(0, || crate::proc::crash::record_for_test(reason, frame));
    let want = format!(
        "crash {me} piper\nwhy fault: test\npc 0x1111\nlr 0x2222\nat 0xaaa1\nat 0xaaa2\n\n"
    );
    assert_eq!(crashes(), want);
    for len in [1, 7, want.len() - 1, want.len(), want.len() + 1] {
        assert_eq!(crashes_by(len), want, "in pieces of {len}");
    }
    assert_eq!(crate::dev::read(&open_crashes(OREAD), u64::MAX, &mut [0; 8]), Ok(0));
}

/// The walk reads only whole records in the stack, at a multiple of 8, each above the last, and
/// so ends whatever a program puts there.
#[test]
fn a_wild_chain_ends_the_walk() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    start_with_stack(&mut page);
    let base = page.as_ptr() as usize;
    let [bottom, middle, top] = [0, 512, STACK - 2 * WORD].map(|at| on_stack(&page, at));
    for at in (0..LEN - WORD).step_by(2 * WORD) {
        put(&mut page, base + at, 1, 0xbad);
    }
    let wild = [
        0,
        1,
        WORD,
        base,
        bottom - WORD,
        bottom - 2 * WORD,
        middle + 1,
        middle + 4,
        top + 1,
        top + WORD,
        top + 2 * WORD,
        base + LEN,
        1 << 63 | middle,
        usize::MAX,
        usize::MAX - 7,
        usize::MAX - 15,
        isize::MAX as usize,
    ];
    for next in wild {
        assert_eq!(walked(&mut page, next), [], "{next:#x}");
        put(&mut page, middle, next, 0xaaa1);
        assert_eq!(walked(&mut page, middle), [0xaaa1], "{next:#x}");
        put(&mut page, middle, 0, 0xbad);
    }
    for next in [middle, middle - 2 * WORD, bottom] {
        put(&mut page, middle, next, 0xaaa1);
        assert_eq!(walked(&mut page, middle), [0xaaa1], "{next:#x}");
    }
    put(&mut page, bottom, top, 1);
    put(&mut page, top, 0, 2);
    assert_eq!(walked(&mut page, bottom), [1, 2]);
    put(&mut page, bottom, top, 0);
    assert_eq!(walked(&mut page, bottom), []);
}

/// The machine comes from the fault with interrupts masked, and they come in from then on, also
/// between two steps of the walk.
#[test]
fn interrupts_come_in_during_the_walk() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    let steps = 5;
    let before_the_record = |after| {
        start_with_stack(&mut page);
        let first = on_stack(&page, 0);
        for i in 0..steps {
            put(&mut page, first + i * 2 * WORD, first + (i + 1) * 2 * WORD, 1);
        }
        let mut frame = frame_at(&mut page, 0x1111, first);
        let was_empty = Rc::new(Cell::new(false));
        let sink = Rc::clone(&was_empty);
        let look = move || sink.set(crashes().is_empty());
        crate::arch::splhi();
        preempt_after(after, look, || fault(&mut frame, "why"));
        was_empty.get()
    };
    let places = (0..100).map(before_the_record).take_while(|&was_empty| was_empty).count();
    assert!(places > steps, "{places}");
    clear();
}

/// A chain is cut after 32 callers.
#[test]
fn a_long_chain_is_cut() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    start_with_stack(&mut page);
    let at = |i: usize, page: &UserPage| on_stack(page, i * 2 * WORD);
    for i in 0..STACK / (2 * WORD) {
        let (from, next) = (at(i, &page), at(i + 1, &page));
        put(&mut page, from, next, i + 1);
    }
    let first = at(0, &page);
    assert_eq!(walked(&mut page, first), (1..=NFRAME).collect::<Vec<_>>());
    let late = at(STACK / (2 * WORD) - 3, &page);
    assert_eq!(walked(&mut page, late).len(), 3);
}

/// A fault in a note handler shows what the note interrupted too, within the same limit, and
/// one after the handler does not.
#[test]
fn a_fault_in_a_handler_has_both_chains() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    let me = start_with_stack(&mut page);
    let [low, high] = [64, 1024].map(|offset| on_stack(&page, offset));
    put(&mut page, high, 0, 0xccc1);
    let mut frame = frame_at(&mut page, 0x1111, high);
    frame.sp = high as u64;
    call(NOTIFY, HANDLER);
    note(me, "interrupt");
    go_back(&mut frame);
    assert_eq!((frame.pc, frame.regs[29]), (HANDLER, 0));
    let mut plain = frame;
    fault(&mut plain, "one");
    let interrupted = "in note\npc 0x1111\nlr 0x2222\nat 0xccc1\n\n";
    assert_eq!(
        crashes(),
        format!("crash {me} piper\nwhy one\npc {HANDLER:#x}\nlr 0x0\n{interrupted}")
    );

    for (handled, left) in [(3, 1), (NFRAME - 1, 1), (NFRAME, 0), (NFRAME + 3, 0)] {
        let me = start_with_stack(&mut page);
        put(&mut page, high, 0, 0xccc1);
        let mut frame = frame_at(&mut page, 0x1111, high);
        frame.sp = high as u64;
        call(NOTIFY, HANDLER);
        note(me, "interrupt");
        go_back(&mut frame);
        for i in 0..handled {
            let next = if i + 1 < handled { low + (i + 1) * 2 * WORD } else { 0 };
            put(&mut page, low + i * 2 * WORD, next, 0xddd0);
        }
        frame.regs[29] = low as u64;
        fault(&mut frame, "two");
        let all = crashes();
        let (own, other) = all.split_once("in note\npc 0x1111\nlr 0x2222\n").expect("two chains");
        assert_eq!(own.matches("at 0xddd0\n").count(), handled.min(NFRAME));
        assert_eq!(other, format!("{}\n", "at 0xccc1\n".repeat(left)));
    }

    let me = start_with_stack(&mut page);
    let mut frame = frame_at(&mut page, 0x1111, 0);
    frame.sp = high as u64;
    call(NOTIFY, HANDLER);
    note(me, "interrupt");
    go_back(&mut frame);
    noted_call(&mut frame, NCONT);
    fault(&mut frame, "three");
    assert!(!crashes().contains("in note"));
}

/// The last 8 crashes are kept, the oldest first, until `clear` is written.  An end that is no
/// fault leaves none.
#[test]
fn the_last_crashes_are_kept() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    let whys = || -> Vec<String> {
        let all = crashes();
        all.lines().filter_map(|line| line.strip_prefix("why ")).map(String::from).collect()
    };
    start_with_stack(&mut page);
    assert_eq!(crashes(), "");
    dies(|| call(EXITS, 0));
    assert_eq!(crashes(), "");
    let mut want: Vec<String> = Vec::new();
    for i in 0..3 * NCRASH {
        start(&mut page);
        let mut frame = frame_at(&mut page, 0, 0);
        fault(&mut frame, &i.to_string());
        want.push(i.to_string());
        assert_eq!(whys(), want[want.len().saturating_sub(NCRASH)..]);
    }
    start(&mut page);
    for mode in [OWRITE, OWRITE | OTRUNC, ORDWR] {
        let chan = open_crashes(mode);
        for wrong in [&b""[..], b"clea", b"clears", b"kill", b"\xff"] {
            assert_eq!(crate::dev::write(&chan, 0, wrong), Err(ERR_BADCTL));
        }
        assert_eq!(whys().len(), NCRASH);
        assert_eq!(crate::dev::write(&chan, 0, b"clear\n"), Ok(6));
        assert_eq!(crashes(), "");
        for i in 0..NCRASH + 1 {
            start(&mut page);
            fault(&mut frame_at(&mut page, 0, 0), &i.to_string());
        }
        assert_eq!((whys().len(), whys()[0].as_str()), (NCRASH, "1"));
        start(&mut page);
    }
    let ns = crate::namespace::boot().expect("there is memory");
    let chan = crate::namespace::lookup(&ns, b"/proc/crash", true).expect("it is there");
    assert_eq!(crate::dev::open(chan, OREAD | OTRUNC).err(), Some(ERR_BADARG));
    clear();
}

/// The longest records there can be are read whole, though they are more than one read holds.
#[test]
fn the_longest_records_are_whole() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    clear();
    let last = STACK / (2 * WORD) - 1;
    let qid = Qid { path: u64::MAX, version: 0, ty: 0 };
    let place = Place { dev: crate::dev::MOUNT, instance: u64::MAX, qid };
    let longest = Edition { place, version: u32::MAX };
    for _ in 0..NCRASH {
        start(&mut page);
        let base = page.as_ptr() as usize;
        let mut segments = Segments::new();
        let stack = Segment::new(Kind::Stack, base, base + LEN, Perms::of(Kind::Stack));
        segments.push(stack).expect("room");
        set_segments_for_test(segments);
        crate::proc::set_program_for_test(
            &[b'p'; crate::dev::PATH_MAX],
            Some(longest),
            &[b'n'; 28],
        );
        for i in 0..last {
            put(&mut page, base + i * 2 * WORD, base + (i + 1) * 2 * WORD, usize::MAX - i);
        }
        fault(&mut frame_at(&mut page, u64::MAX, base), &"r".repeat(DEATH_REASON_LEN));
    }
    let all = crashes();
    assert!(all.len() > IOUNIT, "{}", all.len());
    let ends = format!("at {:#x}\n\n", usize::MAX - (NFRAME - 1));
    assert_eq!(all.matches(&ends).count(), NCRASH);
    assert!(all.ends_with(&ends));
    let file = "\nfile M 4294967295 0xffffffffffffffff 4294967295\npc 0x";
    assert_eq!(all.matches(file).count(), NCRASH);
    clear();
}

/// What a program chose of its name and path stays on its line.
#[test]
fn a_name_cannot_forge_a_line() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(LEN);
    let me = start_with_stack(&mut page);
    let path = b"/bin/a\nat 0x1\x7f\xff b\xc3\xa9";
    crate::proc::set_program_for_test(path, None, b"a b\nwhy\r\xff\xc3\xa9");
    fault(&mut frame_at(&mut page, 1, 0), "why");
    let line = "text /bin/a?at 0x1?\u{fffd} b\u{e9}";
    let name = "a b?why?\u{fffd}\u{e9}";
    assert_eq!(crashes(), format!("crash {me} {name}\nwhy why\n{line}\npc 0x1\nlr 0x2222\n\n"));
    clear();
}
