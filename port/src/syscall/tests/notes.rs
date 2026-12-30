//! Notes from the calls that send, handle and end them to the frame the machine returns
//! to user mode with.

use super::exec::{PARTS, exec_call, serve};
use super::mount::{failed_with, in_a_process, live, mount_call};
use super::*;
use crate::arch::{TestFrame, at_next_switch, preempt_after, set_test_monotonic_ns};
use crate::chan::Chan;
use crate::dev::{ERR_BADARG, ERR_INTERRUPTED, ERR_PERM};
use crate::devmnt::tests::{jam, resume, server, stall_in_request};
use crate::proc::note::{ERR_BADNOTE, ERR_FULL, ERR_NOT_HANDLING, NNOTE, Note, before_user, group};
use crate::proc::tests::load::program;
use crate::proc::tests::set_running;
use crate::proc::{ERR_GONE, Pid, end_for_test, is_asleep, kproc, status_for_test, up};
use crate::segment::UZERO;
use crate::sleep::{Rendez, Wait, timer_tick};
use ninep::msg::T;
use std::boxed::Box;
use std::cell::Cell;
use std::format;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;

/// The handler of the tests, which nothing runs.
pub(super) const HANDLER: u64 = 0x1_2340;

/// Nanoseconds in a millisecond.
const MS: u64 = 1_000_000;

/// Make a new process with `page` as its memory run, and give its pid.
pub(super) fn start(page: &mut UserPage) -> Pid {
    current_process_with(0, page);
    let me = up().expect("a process");
    set_running(me);
    me
}

/// What a program that has its stack at the end of `page` was doing when it came to the
/// kernel, with a different value in each register.
pub(super) fn program_in(page: &mut UserPage) -> TestFrame {
    let end = page.as_mut_ptr() as u64 + page.len() as u64;
    TestFrame {
        regs: core::array::from_fn(|i| 0x1000 + i as u64),
        sp: end & !0xf,
        pc: 0x5678,
        status: 0x8000_0000,
        thread: 0x9abc,
    }
}

/// The handle the machine would give for `frame`.
pub(super) fn handle(frame: &mut TestFrame) -> usize {
    (&raw mut *frame).expose_provenance()
}

/// Return to user mode with `frame`.
pub(super) fn go_back(frame: &mut TestFrame) {
    before_user(Some(handle(frame)));
}

pub(super) fn call(number: u64, arg: u64) -> u64 {
    dispatch(number, [arg, 0, 0, 0, 0, 0], 0)
}

pub(super) fn noted_call(frame: &mut TestFrame, how: u64) -> u64 {
    dispatch(NOTED, [how, 0, 0, 0, 0, 0], handle(frame))
}

/// Write `text` to `file` in the directory of the process `pid`.
fn send(pid: Pid, file: &str, text: &[u8]) -> crate::Result<usize> {
    let path = format!("/proc/{pid}/{file}");
    let ns = crate::namespace::boot().expect("there is memory");
    let chan = crate::dev::open(crate::namespace::lookup(&ns, path.as_bytes(), true)?, OWRITE)?;
    crate::dev::write(&chan, 0, text)
}

pub(super) fn note(pid: Pid, text: &str) {
    assert_eq!(send(pid, "note", text.as_bytes()), Ok(text.len()));
}

/// The text the handler that `frame` enters is given.
fn given(page: &UserPage, frame: &TestFrame) -> String {
    assert_eq!((frame.pc, frame.status, frame.sp % 16), (HANDLER, 0, 0));
    assert_eq!(frame.sp, frame.regs[0]);
    let from = frame.regs[0] as usize - page.as_ptr() as usize;
    String::from_utf8(page[from..from + frame.regs[1] as usize].to_vec()).expect("text")
}

/// What the running process ends with in `f`, which must not come back.
pub(super) fn dies<R>(f: impl FnOnce() -> R) -> String {
    let me = up().expect("a process");
    let ended = catch_unwind(AssertUnwindSafe(f));
    assert!(ended.is_err(), "it goes on");
    status_for_test(me).expect("it ended")
}

/// A handler is entered below the stack of what it interrupts, with the note, and in the
/// state a program starts in.  Whatever it does to its registers and to the memory of the
/// process, the end of it brings back every register, the result of the call that was
/// interrupted among them, and that call's error string.
#[test]
fn a_handled_note_goes_back_to_what_it_interrupted() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    assert_eq!(call(NOTIFY, HANDLER), 0);
    let mut frame = program_in(&mut page);
    go_back(&mut frame);
    assert_eq!(frame, program_in(&mut page));

    for text in ["interrupt", "sixteen bytes ok", "x"] {
        note(me, text);
        frame.regs[0] = failed(ERR_INTERRUPTED);
        let interrupted = frame;
        go_back(&mut frame);
        assert_eq!(given(&page, &frame), text);
        assert_eq!((frame.thread, frame.regs[2..] == [0; 29]), (interrupted.thread, true));
        assert!(frame.sp as usize + text.len() <= interrupted.sp as usize);

        assert_eq!(call(CLOSE, 9), ERR);
        assert_ne!(last_error(), ERR_INTERRUPTED.as_bytes());
        page.fill(0xff);
        frame = TestFrame { regs: [7; 31], sp: frame.sp - 512, pc: 1, status: u64::MAX, thread: 2 };
        assert_eq!(noted_call(&mut frame, NCONT), ERR);
        assert_eq!(frame, interrupted);
        assert_eq!(last_error(), ERR_INTERRUPTED.as_bytes());
    }
    assert_eq!(status_for_test(me), None);
}

/// A handler starts with its floating-point registers clean and the program goes on with
/// its own, and a child made in the handler goes back to what its parent's had.
#[test]
fn a_note_keeps_the_fp_registers() {
    use crate::arch::{fp_for_test, set_fp_for_test};
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    note(me, "interrupt");
    set_fp_for_test(7);
    let mut frame = program_in(&mut page);
    go_back(&mut frame);
    assert_eq!(fp_for_test(), Some(0));

    set_fp_for_test(8);
    let child = fork(0);
    assert_eq!(fp_for_test(), Some(8));
    for pid in [me, child] {
        set_running(pid);
        set_fp_for_test(9);
        let mut frame = frame;
        assert_ne!(noted_call(&mut frame, NCONT), ERR);
        assert_eq!(fp_for_test(), Some(7));
    }
}

/// A program starts with its floating-point registers clean, whatever had them before.
#[test]
fn a_new_program_has_clean_fp_registers() {
    use crate::arch::{enter_user_args, fp_for_test, set_fp_for_test, user_start};
    use std::panic::{AssertUnwindSafe, catch_unwind};
    let _lock = crate::proc::lock_for_test();
    // SAFETY: in a test this enters nothing.
    let enter = || unsafe { enter_user_args(0, 0, 0, 0, 0) };
    for start in [&enter as &dyn Fn(), &|| user_start(0, 0, 0, 0, 0)] {
        set_fp_for_test(7);
        let _ = catch_unwind(AssertUnwindSafe(start));
        assert_eq!(fp_for_test(), Some(0));
    }
}

/// Notes that come while a handler runs wait, wake nobody, and are handled after it, in
/// order.  A kill ends a sleep of the handler.
#[test]
fn a_note_is_held_while_a_handler_runs() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    let mut frame = program_in(&mut page);
    note(me, "first");
    go_back(&mut frame);
    let handling = frame;

    note(me, "second");
    go_back(&mut frame);
    assert_eq!(frame, handling);
    set_test_monotonic_ns(0);
    at_next_switch(move || {
        note(me, "third");
        assert!(is_asleep(me), "a held note woke it");
        set_test_monotonic_ns(50 * MS);
        timer_tick();
        assert!(!is_asleep(me));
    });
    assert_eq!(call(SLEEP, 50), 0);
    set_running(me);

    for text in ["second", "third"] {
        assert_eq!(noted_call(&mut frame, NCONT), 0x1000);
        assert_eq!(frame, program_in(&mut page));
        go_back(&mut frame);
        assert_eq!(given(&page, &frame), text);
    }
    at_next_switch(move || {
        assert!(is_asleep(me));
        crate::proc::kill(me).expect("it lives");
        assert!(!is_asleep(me), "it sleeps on");
        set_running(me);
    });
    failed_with(call(SLEEP, 50), ERR_INTERRUPTED);
    assert_eq!(dies(|| go_back(&mut frame)), "killed");
}

/// Five notes wait, and the sender of a sixth is told.
#[test]
fn a_sixth_note_is_refused() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    let texts: [String; NNOTE] = core::array::from_fn(|i| format!("note {i}"));
    texts.iter().for_each(|text| note(me, text));
    assert_eq!(send(me, "note", b"one more"), Err(ERR_FULL));
    let mut frame = program_in(&mut page);
    for text in &texts {
        go_back(&mut frame);
        assert_eq!(given(&page, &frame), *text);
        noted_call(&mut frame, NCONT);
    }
    go_back(&mut frame);
    assert_eq!(frame, program_in(&mut page));
}

/// A kill wins over a note, whichever comes first, and a process that is marked, has
/// ended or runs no program takes none.
#[test]
fn a_note_needs_a_process_that_goes_on() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    note(me, "too late");
    crate::proc::kill(me).expect("it lives");
    assert_eq!(send(me, "note", b"later"), Err(ERR_GONE));
    let mut frame = program_in(&mut page);
    assert_eq!(dies(|| go_back(&mut frame)), "killed");
    assert_eq!(send(me, "note", b"later"), Err(ERR_GONE));

    let me = start(&mut page);
    let kernel = kproc("kernel", |_| {}, 0);
    for file in ["note", "notepg"] {
        assert_eq!(send(kernel, file, b"note"), Err(ERR_PERM));
    }
    crate::proc::close_files_for_test(me);
    assert_eq!(send(me, "note", b"while it ends"), Err(ERR_GONE));
}

/// With no handler, and with one that asks for it, a process ends with the note, cut at
/// a whole character when it is longer than a status.
#[test]
fn a_note_ends_a_process_with_its_text() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let long = format!("a{}", "\u{e9}".repeat(60));
    for (text, status) in [("hangup", "hangup"), (&long, &long[..95])] {
        let me = start(&mut page);
        let mut frame = program_in(&mut page);
        note(me, text);
        assert_eq!(dies(|| go_back(&mut frame)), status);

        let me = start(&mut page);
        note(me, text);
        assert_eq!(dies(|| before_user(None)), status);

        let me = start(&mut page);
        call(NOTIFY, HANDLER);
        note(me, text);
        before_user(None);
        go_back(&mut frame);
        assert_eq!(dies(|| noted_call(&mut frame, NDFLT)), status);
    }
    start(&mut page);
    call(NOTIFY, HANDLER);
    call(NOTIFY, 0);
    note(up().expect("a process"), "hangup");
    assert_eq!(dies(|| go_back(&mut program_in(&mut page))), "hangup");
}

/// The end of a handler is an error when none runs, and when it asks for nothing there
/// is, and changes no register then.
#[test]
fn a_noted_needs_a_handler() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    let mut frame = program_in(&mut page);
    for _ in 0..2 {
        for how in [NCONT, NDFLT, 2] {
            failed_with(noted_call(&mut frame, how), ERR_NOT_HANDLING);
        }
        assert_eq!(frame, program_in(&mut page));
        note(me, "note");
        go_back(&mut frame);
        let handling = frame;
        failed_with(noted_call(&mut frame, 2), ERR_BADARG);
        assert_eq!(frame, handling);
        noted_call(&mut frame, NCONT);
    }
}

/// A note is not put where the process has no memory to write, nor on a stack that is
/// not aligned.  The process ends, and the kernel does not touch the address.
#[test]
fn a_bad_stack_ends_the_process() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let base = page.as_ptr() as u64;
    let bad = "sys: bad address";
    for (sp, status) in [
        (0, bad),
        (base.next_multiple_of(16), bad),
        (0xffff_8000_0000_1000, bad),
        (!0xf, bad),
        ((base + 512) & !0xf | 8, "sys: odd stack"),
    ] {
        let me = start(&mut page);
        call(NOTIFY, HANDLER);
        note(me, "note");
        let mut frame = TestFrame { sp, ..program_in(&mut page) };
        assert_eq!(dies(|| go_back(&mut frame)), status, "{sp:#x}");
        assert!(page.iter().all(|&byte| byte == 0));
    }
}

/// What is written is a note up to a NUL, as much of it as fits, and must be text.
#[test]
fn a_note_is_text() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    for bad in [&b""[..], b"\0", b"\0note", b"\xff", b"note\xff"] {
        assert_eq!(send(me, "note", bad), Err(ERR_BADNOTE));
        assert_eq!(send(me, "notepg", bad), Err(ERR_BADNOTE));
    }
    for file in ["note", "notepg"] {
        assert_eq!(send(me, file, &[b'a'; 4 * NOTE_LEN + 1]), Err(ERR_BADNOTE));
    }
    let long = format!("a{}", "\u{e9}".repeat(NOTE_LEN));
    for (sent, text) in [("cut\0\u{e9}", "cut"), ("line\n", "line\n"), (&long, &long[..127])] {
        note(me, sent);
        let mut frame = program_in(&mut page);
        go_back(&mut frame);
        assert_eq!(given(&page, &frame), text);
        noted_call(&mut frame, NCONT);
    }
}

/// An alarm goes off at the first tick at its time or after it, once, and ends a sleep.
/// A new one takes the place of the old and says what that had left, and 0 clears it.
#[test]
fn an_alarm_is_a_note() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    let mut frame = program_in(&mut page);
    let mut tick_at = |ns: u64| {
        set_test_monotonic_ns(ns);
        timer_tick();
        frame = program_in(&mut page);
        go_back(&mut frame);
        let has_note = frame.pc == HANDLER;
        if has_note {
            assert_eq!(given(&page, &frame), "alarm");
            noted_call(&mut frame, NCONT);
        }
        has_note
    };
    assert!(!tick_at(0));
    assert_eq!(call(ALARM, 50), 0);
    assert!(!tick_at(50 * MS - 1));
    assert!(tick_at(50 * MS));
    assert!(!tick_at(200 * MS));

    assert_eq!(call(ALARM, 100), 0);
    assert!(!tick_at(230 * MS + 1));
    assert_eq!(call(ALARM, 10), 70);
    assert_eq!(call(ALARM, 0), 10);
    assert!(!tick_at(400 * MS));
    assert_eq!(call(ALARM, u64::MAX), 0);
    assert!(!tick_at(500 * MS));
    assert!(call(ALARM, 20) > 1 << 40);

    at_next_switch(move || {
        assert!(is_asleep(me));
        set_test_monotonic_ns(520 * MS);
        timer_tick();
        assert!(!is_asleep(me), "it sleeps on");
        set_running(me);
    });
    failed_with(call(SLEEP, 3_600_000), ERR_INTERRUPTED);
    set_test_monotonic_ns(0);
}

/// The alarm of a process that ends goes with it: it does not go off for the next
/// process in its slot, nor for a child.
#[test]
fn an_alarm_ends_with_its_process() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    set_test_monotonic_ns(0);
    call(ALARM, 10);
    let child = dispatch(RFORK, [RFPROC, 0, 0, 0, 0, 0], 1) as Pid;
    crate::proc::close_files_for_test(me);
    set_test_monotonic_ns(20 * MS);
    timer_tick();
    assert!(!crate::proc::has_note_for_test(me) && !crate::proc::has_note_for_test(child));
    end_for_test(me);
    let aspace = crate::arch::aspace_make().expect("a space");
    let next = crate::proc::uproc("next", aspace, crate::segment::Segments::new(), 0, 0, None);
    timer_tick();
    assert!(!crate::proc::has_note_for_test(next));
    set_test_monotonic_ns(0);
}

/// Make a child of the running process with `flags`.
fn fork(flags: u64) -> Pid {
    let child = dispatch(RFORK, [RFPROC | flags, 0, 0, 0, 0, 0], 1);
    assert_ne!(child, ERR);
    child as Pid
}

/// What `noteid` of the process `pid` reads as.
fn noteid(pid: Pid) -> String {
    let ns = crate::namespace::boot().expect("there is memory");
    let path = format!("/proc/{pid}/noteid");
    let chan = crate::namespace::lookup(&ns, path.as_bytes(), true).expect("it is there");
    let mut buf = [0; 32];
    let n = crate::dev::read(&crate::dev::open(chan, OREAD).expect("it opens"), 0, &mut buf);
    String::from_utf8(buf[..n.expect("it reads")].to_vec()).expect("text")
}

/// A note to a group gets to its processes but the one that writes it, whichever of them
/// the file is of, and a full queue keeps it from no other.  [`RFNOTEG`] starts a group,
/// for the child or, alone, for the caller.
#[test]
fn a_note_group_gets_a_note() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    let (a, b, apart) = (fork(0), fork(0), fork(RFNOTEG));
    kproc("kernel", |_| {}, 0);
    let has = || [me, a, b, apart].map(crate::proc::has_note_for_test);
    let take = || [me, a, b, apart].iter().for_each(|&pid| crate::proc::take_notes_for_test(pid));
    assert_eq!([a, b].map(group), [group(me); 2]);
    assert_ne!(group(apart), group(me));
    assert_eq!(noteid(a), format!("{}", group(a).expect("it lives")));

    for target in [me, a] {
        assert_eq!(send(target, "notepg", b"interrupt"), Ok(9));
        assert_eq!(has(), [false, true, true, false]);
        take();
    }
    assert_eq!(send(apart, "notepg", b"interrupt"), Ok(9));
    assert_eq!(has(), [false, false, false, true]);
    take();
    (0..NNOTE).for_each(|_| note(a, "fill"));
    assert_eq!(send(me, "notepg", b"interrupt"), Err(ERR_FULL));
    assert_eq!(has(), [false, true, true, false]);
    take();

    assert_eq!(call(RFORK, RFNOTEG), 0);
    assert_eq!(send(a, "notepg", b"interrupt"), Ok(9));
    assert_eq!(has(), [false, true, true, false]);
    assert_ne!(group(me), group(a));
}

/// The interrupt key sends its note to every process of the group that asked for it last,
/// the one it interrupts too, though nobody reads the console, and to no other.  With no
/// group, or one whose processes have ended, it only drops the line.
#[test]
fn the_interrupt_key_notes_a_group() {
    let _lock = crate::proc::lock_for_test();
    interrupt_key_notes_a_group(crate::devcons::tests::type_keys);
    interrupt_key_notes_a_group(|keys| {
        keys.iter().for_each(|&key| crate::devcons::receive_key(key.into()));
    });
}

/// Check that the interrupt key notes a group when `type_keys` types it.
fn interrupt_key_notes_a_group(type_keys: fn(&[u8])) {
    crate::devcons::tests::reset();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    let (child, apart) = (fork(0), fork(RFNOTEG));
    let press = || type_keys(b"line\x03");
    let has = || [me, child, apart].map(crate::proc::has_note_for_test);
    let take = || [me, child, apart].map(crate::proc::take_notes_for_test);
    press();
    assert_eq!(has(), [false; 3]);

    let consctl = path_call(&mut page, OPEN, b"/dev/consctl", [OWRITE, 0]);
    assert_eq!(write_call(&mut page, consctl, b"notegroup"), 9);
    crate::devcons::tests::press_interrupt_key(|| assert_eq!(has(), [false; 3], "no echo yet"));
    assert_eq!(has(), [true, true, false]);
    take();
    call(CLOSE, consctl);
    press();
    assert_eq!(has(), [true, true, false]);
    take();
    call(RFORK, RFNOTEG);
    press();
    assert_eq!(has(), [false, true, false]);
    take();

    set_running(apart);
    let consctl = path_call(&mut page, OPEN, b"/dev/consctl", [OWRITE, 0]);
    assert_eq!(write_call(&mut page, consctl, b"notegroup"), 9);
    press();
    assert_eq!(has(), [false, false, true]);
    take();
    end_for_test(apart);
    set_running(me);
    press();
    assert!(!crate::proc::has_note_for_test(me) && !crate::proc::has_note_for_test(child));
    let cons = path_call(&mut page, OPEN, b"/dev/cons", [OREAD, 0]);
    crate::devcons::tests::type_keys(b"\n");
    let at = page.as_mut_ptr() as u64;
    assert_eq!(dispatch(PREAD, [cons, at, 8, u64::MAX, 0, 0], 0), 1);
    crate::devcons::tests::reset();
}

/// The interrupt key is given to the group of a process by its pid, whoever writes that, and
/// not to a process that has ended, nor to one of the kernel's, which has no group.
#[test]
fn the_interrupt_key_is_given_by_pid() {
    let _lock = crate::proc::lock_for_test();
    crate::devcons::tests::reset();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    let (apart, ended) = (fork(RFNOTEG), fork(RFNOTEG));
    end_for_test(ended);
    let kernel = kproc("kernel", |_| {}, 0);
    let consctl = path_call(&mut page, OPEN, b"/dev/consctl", [OWRITE, 0]);
    let mut give = |text: &str| write_call(&mut page, consctl, text.as_bytes());
    let noted = || {
        crate::devcons::tests::type_keys(b"\x03");
        let noted = [me, apart, kernel].map(crate::proc::has_note_for_test);
        [me, apart].into_iter().for_each(crate::proc::take_notes_for_test);
        noted
    };
    for text in [format!("notegroup {apart}"), format!("notegroup  {apart}\n")] {
        assert_eq!(give("notegroup"), 9);
        assert_eq!(noted(), [true, false, false]);
        assert_eq!(give(&text), text.len() as u64);
        assert_eq!(noted(), [false, true, false]);
    }
    for (pid, err) in [(ended, ERR_GONE), (0, ERR_GONE), (Pid::MAX, ERR_GONE), (kernel, ERR_PERM)] {
        assert_eq!(give(&format!("notegroup {pid}")), ERR);
        assert_eq!(last_error(), err.as_bytes(), "{pid}");
        assert_eq!(noted(), [false, true, false], "{pid}");
    }
    crate::devcons::tests::reset();
}

/// `pid` and `ppid` are of the process that reads, whoever opened the file.
#[test]
fn a_process_reads_its_own_pid() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    let fds = [&b"/dev/pid"[..], b"/dev/ppid"].map(|p| path_call(&mut page, OPEN, p, [OREAD, 0]));
    let child = fork(0);
    let at = page.as_mut_ptr() as u64;
    for (pid, want) in [(me, [me, 0]), (child, [child, me])] {
        set_running(pid);
        for (fd, want) in fds.into_iter().zip(want) {
            let n = dispatch(PREAD, [fd, at, 32, 0, 0, 0], 0);
            assert_eq!(page[..n as usize], *format!("{want}").as_bytes());
        }
    }
}

/// A child has the handler and none of the notes.  When it is made in a handler it is in
/// that handler, and goes back to what that interrupted, with the error string of then.
/// A process with a note to handle makes none.
#[test]
fn a_child_has_the_handler() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    let child = fork(0);
    note(me, "for the parent");
    failed_with(dispatch(RFORK, [RFPROC, 0, 0, 0, 0, 0], 1), ERR_INTERRUPTED);

    call(CLOSE, 9);
    let error = last_error();
    let mut frame = program_in(&mut page);
    go_back(&mut frame);
    noted_call(&mut frame, 2);
    assert_ne!(last_error(), error);
    note(me, "for the parent too");
    let within = fork(0);
    assert!(!crate::proc::has_note_for_test(within));
    let own = frame;
    for (pid, runs) in [(child, false), (within, true)] {
        set_running(pid);
        let mut frame = own;
        assert_eq!(noted_call(&mut frame, NCONT) != ERR, runs);
        assert_eq!(frame == program_in(&mut page), runs);
        assert_eq!(last_error() == error, runs);
    }
}

/// An exec forgets the handler, also while it runs, and keeps the notes and the alarm.
/// The new program ends with a note that waits, before it has begun.
#[test]
fn an_exec_forgets_the_handler() {
    in_a_process(|page, conn| {
        let me = up().expect("a process");
        set_test_monotonic_ns(0);
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
        call(NOTIFY, HANDLER);
        call(ALARM, 50);
        note(me, "first");
        failed_with(exec_call(page, b"/bin/f1", &[]).expect_err("a note waits"), ERR_INTERRUPTED);
        let mut frame = program_in(page);
        go_back(&mut frame);
        assert_eq!(given(page, &frame), "first");
        exec_call(page, b"/bin/f1", &[]).expect("it is entered");
        failed_with(noted_call(&mut frame, NCONT), ERR_NOT_HANDLING);
        assert_eq!(call(ALARM, 0), 50);
    });

    in_a_process(|page, conn| {
        let me = up().expect("a process");
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
        call(NOTIFY, HANDLER);
        note(me, "first");
        go_back(&mut program_in(page));
        note(me, "second");
        exec_call(page, b"/bin/f1", &[]).expect("it is ready");
        let mut frame = program_in(page);
        assert_eq!(dies(|| go_back(&mut frame)), "second");
        set_running(me);
    });
}

/// A note does not end the exchange of versions, whose end would hang up on every mount
/// that waits for it: the exchange is finished, the mount fails after, and the next one
/// works.  A kill ends it.
#[test]
fn a_note_leaves_the_version_exchange_alone() {
    let stop_reply = |conn: &Chan, f: Box<dyn FnOnce()>| stall_in_request(conn, 0, f);
    let stop_request = |conn: &Chan, f: Box<dyn FnOnce()>| jam(conn, f);
    for stop in [stop_reply, stop_request] {
        a_noted_mount_goes_on(stop);
    }
    in_a_process(|page, conn| {
        let me = up().expect("a process");
        stall_in_request(conn, 0, move || crate::proc::kill(me).expect("it lives"));
        failed_with(mount_call(page, 0, b"/bin", MREPL, b""), ERR_INTERRUPTED);
        assert!(server(conn, |server| server.hung_up));
    });
}

/// Mount a connection on which `stop` has the exchange of versions wait, and what it is
/// given run in the wait.
fn a_noted_mount_goes_on(stop: fn(&Chan, Box<dyn FnOnce()>)) {
    in_a_process(|page, conn| {
        let me = up().expect("a process");
        call(NOTIFY, HANDLER);
        let far = alloc::sync::Arc::clone(conn);
        let note_and_go_on = move || {
            note(me, "interrupt");
            let near = alloc::sync::Arc::clone(&far);
            stop(&far, Box::new(move || resume(&near)));
        };
        stop(conn, Box::new(note_and_go_on));
        failed_with(mount_call(page, 0, b"/bin", MREPL, b""), ERR_INTERRUPTED);
        assert!(!server(conn, |server| server.hung_up), "a note hung up");
        let mut frame = program_in(page);
        go_back(&mut frame);
        noted_call(&mut frame, NCONT);
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
    });
}

/// A request that a handled note interrupts is flushed, and the session goes on.
#[test]
fn a_session_outlives_a_note() {
    in_a_process(|page, conn| {
        let me = up().expect("a process");
        call(NOTIFY, HANDLER);
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let stat = |page: &mut UserPage| {
            let buf = page.as_mut_ptr() as u64 + 512;
            path_call(page, STATH, b"/bin/f1", [buf, 512])
        };
        for n in 0..2 {
            stall_in_request(conn, n, move || note(me, "interrupt"));
            failed_with(stat(page), ERR_INTERRUPTED);
            let requests = server(conn, |server| server.requests());
            let flushes = requests.iter().filter(|request| request.contains("Flush")).count();
            assert_eq!(flushes, n + 1, "{requests:?}");
            resume(conn);
            let mut frame = program_in(page);
            go_back(&mut frame);
            noted_call(&mut frame, NCONT);
            assert_ne!(stat(page), ERR);
            assert_eq!(live(conn), 1);
        }
    });
}

/// A sleep only a kill ends goes on for a note.
#[test]
fn a_killable_sleep_ignores_a_note() {
    static POINT: Rendez = Rendez::new();
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(64);
    let me = start(&mut page);
    at_next_switch(move || {
        note(me, "note");
        assert!(is_asleep(me), "a note woke it");
        crate::proc::kill(me).expect("it lives");
        assert!(!is_asleep(me), "it sleeps on");
        set_running(me);
    });
    assert_eq!(POINT.sleep_as(Wait::Killable, || false), Err(ERR_INTERRUPTED));
    assert!(!POINT.is_sleeping());
}

/// A note a handler causes itself ends the process with it, whatever other note comes
/// meanwhile, and the handler is not entered again.  A kill that comes after still wins.
#[test]
fn an_own_note_in_a_handler_ends_the_process() {
    let _lock = crate::proc::lock_for_test();
    for after in 0.. {
        let mut page = UserPage::new(1024);
        let me = start(&mut page);
        let at = page.as_mut_ptr() as u64;
        call(NOTIFY, HANDLER);
        call(PIPE, at);
        call(CLOSE, 0);
        let write = || dispatch(PWRITE, [1, at, 8, 0, 0, 0], 0);
        write();
        let mut frame = program_in(&mut page);
        go_back(&mut frame);
        assert_eq!(given(&page, &frame), NOTE_CLOSED_PIPE);
        let other = move || {
            let _ = crate::proc::note::post(me, &Note::new(b"other").expect("text"));
        };
        let (written, cut) = preempt_after(after, other, write);
        set_running(me);
        failed_with(written, crate::devpipe::ERR_CLOSED);
        assert_eq!(send(me, "note", b"later"), Err(ERR_GONE));
        failed_with(call(SLEEP, 50), ERR_INTERRUPTED);
        assert!(!crate::proc::is_killed_for_test(me));
        let is_killed = after % 2 == 1;
        if is_killed {
            crate::proc::kill(me).expect("it lives");
        }
        let status = if is_killed { "killed" } else { NOTE_CLOSED_PIPE };
        assert_eq!(dies(|| go_back(&mut frame)), status);
        if !cut {
            assert!(after > 1);
            return;
        }
    }
}

/// An alarm that goes off while the queue is full comes when there is room.
#[test]
fn an_alarm_waits_for_room() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    let mut frame = program_in(&mut page);
    note(me, "first");
    go_back(&mut frame);
    (0..NNOTE).for_each(|_| note(me, "held"));
    set_test_monotonic_ns(0);
    call(ALARM, 10);
    for now in [10, 20] {
        set_test_monotonic_ns(now * MS);
        timer_tick();
        assert_eq!(call(ALARM, 10), 1);
        assert_eq!(call(ALARM, 0), 10);
        call(ALARM, 10);
        set_test_monotonic_ns((now + 10) * MS);
        timer_tick();
    }
    for _ in 0..NNOTE {
        noted_call(&mut frame, NCONT);
        go_back(&mut frame);
        assert_eq!(given(&page, &frame), "held");
        timer_tick();
    }
    for text in [Some("alarm"), None] {
        noted_call(&mut frame, NCONT);
        timer_tick();
        go_back(&mut frame);
        assert_eq!((frame.pc == HANDLER).then(|| given(&page, &frame)).as_deref(), text);
    }
    set_test_monotonic_ns(0);
}

/// A process that ends takes no note while its files close.
#[test]
fn the_notes_go_before_the_files() {
    in_a_process(|page, conn| {
        let me = up().expect("a process");
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        assert_ne!(path_call(page, OPEN, b"/bin/f1", [OREAD, 0]), ERR);
        let sent = Rc::new(Cell::new(None));
        let seen = Rc::clone(&sent);
        let script = move |_, request: &T| {
            if matches!(request, T::Clunk { .. }) {
                seen.set(Some(crate::proc::note::post(me, &crate::proc::note::CLOSED_PIPE)));
            }
            None
        };
        server(conn, |server| server.script = Some(Box::new(script)));
        crate::proc::close_files_for_test(me);
        assert_eq!(sent.get(), Some(Err(ERR_GONE)));
    });
}

/// Who uses a connection whose other end has closed gets the error and no note: it did
/// not write to a pipe.
#[test]
fn a_dead_connection_sends_no_note() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(64);
    let me = start(&mut page);
    let (near, far) = crate::devpipe::make().expect("a free slot");
    drop(far);
    let wire = crate::dev::connection(&near).expect("a pipe");
    for wait in [Wait::Interruptible, Wait::Killable] {
        assert_eq!(wire.send(&near, b"message", wait), Err(crate::devpipe::ERR_CLOSED));
    }
    assert_eq!(wire.offer_spare(&near, b"message"), Err(crate::devpipe::ERR_CLOSED));
    assert!(!crate::proc::has_note_for_test(me));
}

/// A write that fails because nobody reads the pipe sends the writer one note, and one
/// that the pipe has taken some of before its other end closed sends none.
#[test]
fn a_closed_pipe_notes_the_writer() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let me = start(&mut page);
    let at = page.as_mut_ptr() as u64;
    assert_eq!(call(PIPE, at), 0);
    let write = |len: u64| dispatch(PWRITE, [1, at, len, 0, 0, 0], 0);
    assert_eq!(write(8), 8);
    assert!(!crate::proc::has_note_for_test(me));
    assert_eq!(call(CLOSE, 0), 0);
    failed_with(write(8), crate::devpipe::ERR_CLOSED);
    let mut frame = program_in(&mut page);
    assert_eq!(dies(|| go_back(&mut frame)), NOTE_CLOSED_PIPE);

    let me = start(&mut page);
    call(NOTIFY, HANDLER);
    assert_eq!(call(PIPE, at), 0);
    (0..IOUNIT / 1024 - 1).for_each(|_| assert_eq!(write(1024), 1024));
    assert_eq!(write(1016), 1016);
    let reader = crate::proc::current_fds().expect("descriptors").get(0).expect("it is open");
    assert_eq!(call(CLOSE, 0), 0);
    at_next_switch(move || {
        assert!(is_asleep(me));
        drop(reader);
        assert!(!is_asleep(me), "it sleeps on");
        set_running(me);
    });
    assert_eq!(write(16), 8);
    assert!(!crate::proc::has_note_for_test(me));

    failed_with(write(16), crate::devpipe::ERR_CLOSED);
    let mut frame = program_in(&mut page);
    go_back(&mut frame);
    assert_eq!(given(&page, &frame), NOTE_CLOSED_PIPE);
    noted_call(&mut frame, NCONT);
    assert!(!crate::proc::has_note_for_test(me));
}

/// A note that comes at any point of the delivery of another is delivered after it, once.
#[test]
fn notes_that_meet_are_both_delivered() {
    let _lock = crate::proc::lock_for_test();
    for after in 0.. {
        let mut page = UserPage::new(1024);
        let me = start(&mut page);
        call(NOTIFY, HANDLER);
        note(me, "first");
        let mut frame = program_in(&mut page);
        let (_, cut) = preempt_after(after, move || note(me, "second"), || go_back(&mut frame));
        for text in ["first", "second"] {
            assert_eq!(given(&page, &frame), text);
            noted_call(&mut frame, NCONT);
            assert_eq!(frame, program_in(&mut page));
            go_back(&mut frame);
        }
        assert_eq!(frame, program_in(&mut page));
        if !cut {
            assert!(after > 1);
            return;
        }
    }
}
