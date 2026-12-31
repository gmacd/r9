use super::*;
use alloc::string::String;

mod crash;
mod exec;
mod groups;
mod interrupt;
mod mount;
mod notes;
mod scripts;
mod states;

/// The flags of the groups name a call with [`RFPROC`] and without, but not both
/// flags of one group, and [`RFNOWAIT`] and [`RFMEM`] only with it.  No flags at all and any other
/// flag, such as Plan 9's `RFNOMNT`, are refused.
#[test]
fn rfork_flags_take_rfork_and_the_group_flags() {
    assert!(rfork_flags_ok(RFPROC));
    assert!(rfork_flags_ok(RFPROC | RFNOWAIT));
    assert!(rfork_flags_ok(RFPROC | RFFDG));
    assert!(rfork_flags_ok(RFPROC | RFCFDG));
    assert!(rfork_flags_ok(RFPROC | RFNAMEG));
    assert!(rfork_flags_ok(RFPROC | RFCNAMEG));
    assert!(rfork_flags_ok(RFPROC | RFENVG));
    assert!(rfork_flags_ok(RFPROC | RFCENVG | RFNAMEG));
    assert!(rfork_flags_ok(RFPROC | RFNOWAIT | RFFDG | RFNAMEG));

    assert!(!rfork_flags_ok(0));
    assert!(!rfork_flags_ok(RFNOWAIT));
    assert!(rfork_flags_ok(RFPROC | RFNOTEG | RFFDG));
    assert!(rfork_flags_ok(RFNOTEG));
    assert!(rfork_flags_ok(RFNOTEG | RFFDG | RFCNAMEG | RFENVG));
    for proc in [0, RFPROC] {
        for flag in [RFFDG, RFCFDG, RFNAMEG, RFCNAMEG, RFENVG, RFCENVG] {
            assert!(rfork_flags_ok(proc | flag));
            assert_eq!(rfork_flags_ok(proc | flag | RFNOWAIT), proc != 0);
            assert_eq!(rfork_flags_ok(proc | flag | RFMEM), proc != 0);
        }
        for other in [RFFDG | RFCFDG, RFENVG | RFCENVG, RFNAMEG | RFCNAMEG, 1 << 14] {
            assert!(!rfork_flags_ok(proc | other));
        }
    }
    assert!(!rfork_flags_ok(u64::MAX));
}

/// The `rfork` flags have the values of Plan 9's `libc.h`.
#[test]
fn the_rfork_flags_are_plan_9s() {
    let flags =
        [RFNAMEG, RFENVG, RFFDG, RFNOTEG, RFPROC, RFMEM, RFNOWAIT, RFCNAMEG, RFCENVG, RFCFDG];
    assert_eq!(flags, [0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x400, 0x800, 0x1000]);
}

/// A child that ended with `reason`.
fn ended(pid: crate::proc::Pid, reason: &[u8], user: u64) -> crate::proc::Ended {
    let spent = crate::proc::Spent { user, system: 2_999_999, real: 3_000_000 };
    crate::proc::Ended { pid, reason: crate::proc::DeathReason::from_bytes(reason), spent }
}

/// The wait message is the pid, the times in whole milliseconds and the quoted reason, and its
/// length is what the call returns.  The longest fits.
#[test]
fn await_message_is_pid_times_reason() {
    let mut msg = [0u8; AWAIT_LEN];
    let n = format_await(&ended(5, b"it's", 1_000_000), &mut msg).expect("it fits");
    assert_eq!(&msg[..n], b"5 1 2 3 'it''s'");
    let n = format_await(&ended(5, b"", 0), &mut msg).expect("it fits");
    assert_eq!(&msg[..n], b"5 0 2 3 ''");

    let long = ended(usize::MAX, &[b'\''; crate::proc::DEATH_REASON_LEN], u64::MAX);
    let n = format_await(&long, &mut msg).expect("it fits");
    assert!(msg.starts_with(b"18446744073709551615 18446744073709 2 3 '"));
    assert!(msg[n - 2 * crate::proc::DEATH_REASON_LEN - 2..n].iter().all(|&byte| byte == b'\''));
}

/// A message for `exits` that is too long is cut at a whole character, and one that is not
/// is kept as it is, text or none.
#[test]
fn exits_messages_are_cut_at_a_character() {
    let long = |len: usize, end: &str| ["x".repeat(len).as_str(), end].concat().into_bytes();
    for (message, len) in [
        (long(63, "é"), 63),
        (long(62, "é"), 64),
        (long(61, "€€"), 64),
        (long(62, "€"), 62),
        (long(100, ""), 64),
        (long(63, "\u{10348}"), 63),
        (b"\xc3".to_vec(), 1),
        (b"\xff".repeat(70), 64),
        (Vec::new(), 0),
    ] {
        let reason = exits_reason(&message[..message.len().min(EXITS_MSG_LEN + 1)]);
        assert_eq!(reason.as_bytes(), &message[..len]);
    }
}

/// A wait message that does not fit in the buffer is refused, so the
/// call returns -1 rather than write part of it.
#[test]
fn await_message_that_does_not_fit_is_refused() {
    for len in 0..13 {
        assert_eq!(format_await(&ended(5, b"one", 0), &mut [0; 13][..len]), None);
    }
    assert_eq!(format_await(&ended(5, b"one", 0), &mut [0; 13]), Some(13));
}

/// A seek counts the signed offset from the start, the current offset or the end,
/// refuses to go before the start or to overflow, and fails for any other whence.
#[test]
fn seek_moves_from_where_whence_says() {
    assert_eq!(seek_from(10, 100, 3, SEEK_SET), Ok(3));
    assert_eq!(seek_from(10, 100, 0, SEEK_SET), Ok(0));
    assert_eq!(seek_from(10, 100, 2, SEEK_CUR), Ok(12));
    assert_eq!(seek_from(10, 100, -2, SEEK_CUR), Ok(8));
    assert_eq!(seek_from(10, 100, 0, SEEK_CUR), Ok(10));

    assert_eq!(seek_from(10, 100, -1, SEEK_SET), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(0, 100, -1, SEEK_CUR), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(0, 100, i64::MIN, SEEK_CUR), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(u64::MAX, 100, 1, SEEK_CUR), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(10, 100, 0, SEEK_END), Ok(100));
    assert_eq!(seek_from(10, 100, 5, SEEK_END), Ok(105));
    assert_eq!(seek_from(10, 100, -100, SEEK_END), Ok(0));
    assert_eq!(seek_from(10, 100, -101, SEEK_END), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(10, 100, 0, 9), Err(crate::dev::ERR_BADARG));
}

/// A read or write request longer than the kernel buffer is a short
/// transfer of at most [`IOUNIT`] bytes, not a refusal: the calls
/// limit the checked copy and the range the device is served to what
/// this returns, and a request within the buffer moves its whole
/// length.
#[test]
fn longer_requests_short_transfer_at_iounit() {
    assert_eq!(transfer_len(0), 0);
    assert_eq!(transfer_len(1), 1);
    assert_eq!(transfer_len(IOUNIT as u64 - 1), IOUNIT - 1);
    assert_eq!(transfer_len(IOUNIT as u64), IOUNIT);
    assert_eq!(transfer_len(IOUNIT as u64 + 1), IOUNIT);
    assert_eq!(transfer_len(u64::MAX), IOUNIT);
}

/// The bytes a test's process has as its memory.  Every access of the test goes
/// through one raw pointer, whose provenance is exposed, so none of them takes
/// the memory from the kernel, which gets there by the address alone.
struct UserPage(*mut [u8]);

impl UserPage {
    fn new(len: usize) -> UserPage {
        let page = alloc::boxed::Box::into_raw(alloc::vec![0; len].into_boxed_slice());
        page.cast::<u8>().expose_provenance();
        UserPage(page)
    }
}

impl core::ops::Deref for UserPage {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        // SAFETY: the memory is this page's until it drops, and the kernel
        // writes it only during a system call, which outlives no borrow.
        unsafe { &*self.0 }
    }
}

impl core::ops::DerefMut for UserPage {
    fn deref_mut(&mut self) -> &mut [u8] {
        // SAFETY: as in `deref`.
        unsafe { &mut *self.0 }
    }
}

impl Drop for UserPage {
    fn drop(&mut self) {
        // SAFETY: the pointer came from a box, and nothing uses it any more.
        drop(unsafe { alloc::boxed::Box::from_raw(self.0) });
    }
}

/// Make a user process current, with a descriptor group holding `used` open
/// files and one writable page of its memory at the address of `page`.
fn current_process_with(used: usize, page: &mut UserPage) -> alloc::sync::Arc<crate::fd::FdGroup> {
    use crate::segment::{Kind, Perms, Segment, Segments};

    crate::proc::reset_for_test();
    let fdg = alloc::sync::Arc::new(crate::fd::FdGroup::new());
    let null = crate::namespace::lookup(
        &crate::namespace::boot().expect("there is memory"),
        b"/dev/null",
        true,
    )
    .expect("the null file walks");
    for _ in 0..used {
        fdg.alloc(&null, false).expect("a free descriptor");
    }
    let base = page.as_mut_ptr() as usize;
    let mut segments = Segments::new();
    let data = Segment::new(Kind::Data, base, base + page.len(), Perms::of(Kind::Data));
    segments.push(data).expect("the segment fits");
    let aspace = crate::arch::aspace_make().expect("an address space");
    let pid = crate::proc::uproc("piper", aspace, segments, base, 0, Some(fdg.clone()));
    crate::mach::mach().current.store(pid, core::sync::atomic::Ordering::Relaxed);
    fdg
}

/// The number of pipes that can be made now, all closed again.
fn free_pipes() -> usize {
    let pipes: alloc::vec::Vec<_> =
        core::iter::from_fn(|| crate::devpipe::make().ok()).take(crate::devpipe::NPIPES).collect();
    pipes.len()
}

/// The `pipe` call writes the two lowest free descriptors, and closing them
/// gives the pipe back.
#[test]
fn pipe_places_two_descriptors() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(64);
    let fdg = current_process_with(3, &mut page);
    let buf = page.as_mut_ptr() as u64;

    assert_eq!(dispatch(PIPE, [buf, 0, 0, 0, 0, 0], 0), 0);
    assert_eq!(page[..8], [3, 0, 0, 0, 4, 0, 0, 0]);
    assert_eq!(free_pipes(), crate::devpipe::NPIPES - 1);
    assert_eq!(dispatch(CLOSE, [3, 0, 0, 0, 0, 0], 0), 0);
    assert_eq!(dispatch(CLOSE, [4, 0, 0, 0, 0, 0], 0), 0);
    assert_eq!(free_pipes(), crate::devpipe::NPIPES);
    assert!(fdg.get(3).is_err() && fdg.get(4).is_err());
}

/// A `pipe` call that fails says why and leaves no pipe and no descriptor
/// behind: a buffer that is not the caller's, a group with one free
/// descriptor, and a table with no free pipe.
#[test]
fn a_failed_pipe_leaves_nothing_behind() {
    let _lock = crate::proc::lock_for_test();
    let nfd = crate::fd::NFD;
    let mut page = UserPage::new(64);
    let end = page.as_mut_ptr() as u64 + page.len() as u64;
    let refused = |buf: u64, err: &str| {
        assert_eq!(dispatch(PIPE, [buf, 0, 0, 0, 0, 0], 0), ERR);
        assert_eq!(crate::proc::current_errstr().as_bytes(), err.as_bytes());
    };

    let fdg = current_process_with(3, &mut page);
    refused(end - 4, crate::dev::ERR_BADADDR);
    assert!((3..nfd as u64).all(|fd| fdg.get(fd).is_err()));
    assert_eq!(free_pipes(), crate::devpipe::NPIPES);

    let fdg = current_process_with(nfd - 1, &mut page);
    refused(end - 8, crate::dev::ERR_BADFD);
    assert!(fdg.get(nfd as u64 - 1).is_err());
    assert_eq!(free_pipes(), crate::devpipe::NPIPES);

    let fdg = current_process_with(3, &mut page);
    let pipes: alloc::vec::Vec<_> =
        (0..crate::devpipe::NPIPES).map(|_| crate::devpipe::make().expect("a pipe")).collect();
    refused(end - 8, crate::dev::ERR_NOMEM);
    assert!(fdg.get(3).is_err());
    drop(pipes);
    assert_eq!(free_pipes(), crate::devpipe::NPIPES);
}

/// Make a system call that takes the path `path`, written to the start of
/// `page`, and then `rest`.
fn path_call(page: &mut UserPage, number: u64, path: &[u8], rest: [u64; 2]) -> u64 {
    page[..path.len()].copy_from_slice(path);
    let at = page.as_ptr() as u64;
    dispatch(number, [at, path.len() as u64, rest[0], rest[1], 0, 0], 0)
}

/// Bind `new` onto `old` with `flags`, both written to `page`.
fn bind_call(page: &mut UserPage, new: &[u8], old: &[u8], flags: u64) -> u64 {
    page[..new.len()].copy_from_slice(new);
    page[new.len()..new.len() + old.len()].copy_from_slice(old);
    let at = page.as_ptr() as u64;
    let (newlen, oldlen) = (new.len() as u64, old.len() as u64);
    dispatch(BIND, [at, newlen, at + newlen, oldlen, flags, 0], 0)
}

/// The path `fd2path` gives for `fd`, through `page`.
fn path_of(page: &mut UserPage, fd: u64) -> alloc::vec::Vec<u8> {
    let n = dispatch(FD2PATH, [fd, page.as_mut_ptr() as u64, page.len() as u64, 0, 0, 0], 0);
    page[..n as usize].to_vec()
}

/// Two opens of a mount point have an offset each: the second reads the
/// directory from its start after the first has read it to the end.
#[test]
fn opens_of_a_mount_point_have_their_own_offsets() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let _fdg = current_process_with(0, &mut page);
    let first = path_call(&mut page, OPEN, b"/dev", [OREAD, 0]);
    let second = path_call(&mut page, OPEN, b"/dev", [OREAD, 0]);
    assert_eq!((first, second), (0, 1));

    let (buf, len) = (page.as_mut_ptr() as u64, page.len() as u64);
    let read = |fd| dispatch(PREAD, [fd, buf, len, u64::MAX, 0, 0], 0);
    let n = read(first);
    assert!(n != 0 && n != ERR);
    while read(first) != 0 {}
    assert_eq!(read(second), n);
}

/// The name of the current directory is the path that reached it, so a
/// relative open below a bind and below a `#` name finds the file, and a
/// `..` stops at the root of the device.
#[test]
fn a_relative_path_follows_the_name_that_reached_the_directory() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let _fdg = current_process_with(0, &mut page);
    assert_eq!(bind_call(&mut page, b"/dev", b"/bin", MREPL), 0);

    let cases = [(&b"/bin"[..], &b"cons"[..], &b"/bin/cons"[..]), (b"#c", b"../zero", b"#c/zero")];
    for (dir, file, path) in cases {
        assert_eq!(path_call(&mut page, CHDIR, dir, [0, 0]), 0);
        let fd = path_call(&mut page, OPEN, file, [OREAD, 0]);
        assert_ne!(fd, ERR);
        assert_eq!(path_of(&mut page, fd), path);
    }
    assert_eq!(path_call(&mut page, OPEN, b"/bin/null", [OREAD, 0]), 2);
}

/// Read the directory `fd` with calls of at most `len` bytes until one gives
/// nothing, and return the names each call gave.
fn listing(page: &mut UserPage, fd: u64, len: usize) -> alloc::vec::Vec<alloc::vec::Vec<String>> {
    let mut reads = alloc::vec::Vec::new();
    for _ in 0..LISTING_MAX {
        let at = page.as_mut_ptr() as u64;
        let n = dispatch(PREAD, [fd, at, len as u64, u64::MAX, 0, 0], 0);
        assert_ne!(n, ERR);
        if n == 0 {
            return reads;
        }
        reads.push(names_in(&page[..n as usize]));
    }
    panic!("the directory has no end");
}

/// More reads than any directory of these tests takes.
const LISTING_MAX: usize = 16;

/// The names of the whole records `bytes` holds.
fn names_in(mut bytes: &[u8]) -> alloc::vec::Vec<String> {
    let mut names = alloc::vec::Vec::new();
    while !bytes.is_empty() {
        names.push(ninep::Stat::decode(bytes).expect("a whole record").name.into());
        bytes = &bytes[ninep::record_len(bytes).expect("a size")..];
    }
    names
}

/// Mount the counting device's directories at `paths` on `/bin`, in order, in
/// the current process's name space.
fn union_on_bin(paths: &[u64]) {
    let ns = crate::proc::current_ns();
    let bin = crate::namespace::lookup(&ns, b"/bin", false).expect("bin walks");
    for (i, &path) in paths.iter().enumerate() {
        let qid = crate::chan::Qid { path, version: 0, ty: crate::chan::QTDIR };
        let member =
            crate::chan::Chan::new(crate::dev::COUNTING, qid, b"member").expect("there is memory");
        ns.bind(&member, &bin, if i == 0 { MREPL } else { MAFTER }).expect("the bind takes");
    }
}

/// A union lists its members in order and one read never mixes two.  A buffer
/// that holds one record gives them one at a time, and a member that does not
/// open is passed over.  A seek to the start lists them all again, and any
/// other seek fails.
#[test]
fn a_union_reads_its_members_in_order() {
    use crate::chan::tests::{SEALED, child_names};

    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let _fdg = current_process_with(0, &mut page);
    union_on_bin(&[101, SEALED, 102]);
    let fd = path_call(&mut page, OPEN, b"/bin", [OREAD, 0]);
    let len = page.len();
    let whole = [child_names(101).to_vec(), child_names(102).to_vec()];
    assert_eq!(listing(&mut page, fd, len), whole);
    assert!(listing(&mut page, fd, len).is_empty());

    assert_eq!(dispatch(SEEK, [fd, 5, SEEK_SET, 0, 0, 0], 0), ERR);
    assert_eq!(dispatch(SEEK, [fd, 0, SEEK_SET, 0, 0, 0], 0), 0);
    let single: alloc::vec::Vec<_> =
        whole.concat().into_iter().map(|name| alloc::vec![name]).collect();
    assert_eq!(listing(&mut page, fd, 70), single);
}

/// A buffer too short for the next record fails the read and loses nothing,
/// in the first member and in a later one.  A read at offset 0 takes the union
/// back to its start, one at the Chan's own offset gives what comes next, both
/// move the offset past what they read, and one anywhere else fails.
#[test]
fn a_union_read_that_does_not_move_on_loses_nothing() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let fdg = current_process_with(0, &mut page);
    union_on_bin(&[101, 102]);
    let fd = path_call(&mut page, OPEN, b"/bin", [OREAD, 0]);
    let mut read = |len: u64, offset: u64| {
        let n = dispatch(PREAD, [fd, page.as_mut_ptr() as u64, len, offset, 0, 0], 0);
        if n == ERR { (n, alloc::vec::Vec::new()) } else { (n, names_in(&page[..n as usize])) }
    };
    let own = u64::MAX;
    let names = ["a101", "b101", "a102", "b102"];
    let mut at = 0;
    for name in names {
        assert_eq!(read(8, own).0, ERR);
        assert_eq!(crate::proc::current_errstr().as_bytes(), ninep::ERR_SHORT.as_bytes());
        assert_eq!(read(70, at + 1).0, ERR);
        let (n, given) = read(70, own);
        assert_eq!(given, [name]);
        at += n;
    }
    assert_eq!(read(70, own).0, 0);

    for next in 1..names.len() {
        let (mut at, given) = read(70, 0);
        assert_eq!(given, names[..1]);
        for name in &names[1..next] {
            let (n, given) = read(70, own);
            assert_eq!(given, [*name]);
            at += n;
        }
        let (n, given) = read(70, at);
        assert_eq!(given, [names[next]]);
        assert_eq!(fdg.get(fd).expect("it is open").offset(), at + n);
        assert_eq!(read(70, own).1.first().map(String::as_str), names.get(next + 1).copied());
    }
}

/// Each member opens once, with the union, however often the union is read,
/// and closes once, with the union's Chan and with
/// interrupts enabled.  An unmount in between takes nothing from the reader:
/// the union's Chan holds the table's Chans until it closes too.
#[test]
fn the_members_close_with_the_union() {
    use crate::chan::tests::{closes, masked_closes, opens};

    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let _fdg = current_process_with(0, &mut page);
    union_on_bin(&[101, 102]);
    let (opened, masked) = (opens(), masked_closes());
    let fd = path_call(&mut page, OPEN, b"/bin", [OREAD, 0]);
    assert_eq!(opens(), opened + 3);
    let closed = closes();
    page[..4].copy_from_slice(b"/bin");
    let at = page.as_ptr() as u64;
    assert_eq!(dispatch(UNMOUNT, [0, 0, at, 4, 0, 0], 0), 0);

    for _ in 0..3 {
        assert_eq!(listing(&mut page, fd, 1024).len(), 2);
        assert_eq!(dispatch(SEEK, [fd, 0, SEEK_SET, 0, 0, 0], 0), 0);
    }
    assert_eq!((opens(), closes()), (opened + 3, closed));
    assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);
    assert_eq!((closes(), masked_closes()), (closed + 3, masked));
}

/// A read needs a mode that reads and a write one that writes, whatever
/// flags come with the mode and even when there is nothing to move.  A
/// descriptor that names no file moves nothing either.
#[test]
fn the_open_mode_is_kept_to() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(64);
    let _fdg = current_process_with(0, &mut page);
    let at = page.as_mut_ptr() as u64;
    for (mode, reads, writes) in [
        (OREAD, true, false),
        (OWRITE, false, true),
        (ORDWR, true, true),
        (OREAD | OCEXEC, true, false),
        (OWRITE | OCEXEC, false, true),
    ] {
        let fd = path_call(&mut page, OPEN, b"/dev/null", [mode, 0]);
        for (number, allowed) in [(PREAD, reads), (PWRITE, writes)] {
            for (len, offset) in [(1, 0), (1, u64::MAX), (0, 0), (0, u64::MAX)] {
                crate::proc::set_errstr("");
                let ok = dispatch(number, [fd, at, len, offset, 0, 0], 0) != ERR;
                assert_eq!(ok, allowed);
                let err = if allowed { "" } else { "file not open for that" };
                assert_eq!(crate::proc::current_errstr().as_bytes(), err.as_bytes());
            }
        }
    }
    for number in [PREAD, PWRITE] {
        assert_eq!(dispatch(number, [40, at, 0, 0, 0, 0], 0), ERR);
        assert_eq!(crate::proc::current_errstr().as_bytes(), crate::dev::ERR_BADFD.as_bytes());
    }
    let exec = crate::chan::Chan::new_open(
        crate::dev::ROOT,
        crate::devroot::root_qid(),
        b"/",
        OEXEC | OCEXEC,
    )
    .expect("there is memory");
    assert!(exec.check_readable().is_ok() && exec.check_writable().is_err());
}

/// The stat of a mount point names it by the path, not by what is mounted
/// there, and a buffer too short for that name is refused.
#[test]
fn stat_names_the_last_element_of_the_path() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let _fdg = current_process_with(0, &mut page);
    assert_eq!(bind_call(&mut page, b"/fd", b"/proc", MREPL), 0);
    let buf = page.as_mut_ptr() as u64 + 512;
    for (path, name) in [(&b"/proc"[..], "proc"), (b"/fd", "fd"), (b"/", "/"), (b"#c", "#c")] {
        let n = path_call(&mut page, STATH, path, [buf, 512]);
        assert_ne!(n, ERR);
        assert_eq!(names_in(&page[512..512 + n as usize]), [name]);
        assert_eq!(path_call(&mut page, STATH, path, [buf, n - 1]), ERR);
    }
}

/// A file of the kernel's has its device's letter as its type and no number, and a
/// mode that says what can be done with it, in its stat and in its directory.
#[test]
fn a_kernel_file_says_its_device_and_what_can_be_done() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(2048);
    let _fdg = current_process_with(0, &mut page);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/null", [OREAD, 0]), 0);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/null", [OWRITE, 0]), 1);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/null", [ORDWR, 0]), 2);
    assert_eq!(path_call(&mut page, CREATE, b"/env/v", [OWRITE, 0]), 3);
    let own = |name| std::format!("/proc/{}/{name}", crate::proc::up().expect("it runs"));
    let dir = |mode| ninep::DMDIR | mode;
    let at = page.as_mut_ptr() as u64 + 512;
    for (path, letter, mode) in [
        ("/", b'r', dir(0o555)),
        ("/tmp", b'r', dir(0o555)),
        ("/dev", b'c', dir(0o555)),
        ("/dev/cons", b'c', 0o666),
        ("/env", b'e', dir(0o700)),
        ("/env/v", b'e', 0o600),
        ("/fd", b'd', dir(0o555)),
        ("/fd/0", b'd', 0o400),
        ("/fd/1", b'd', 0o200),
        ("/fd/2", b'd', 0o600),
        ("/fd/1ctl", b'd', 0o400),
        ("/srv", b's', dir(0o777)),
        ("/proc", b'p', dir(0o555)),
        (&own(""), b'p', dir(0o555)),
        (&own("status"), b'p', 0o444),
        (&own("note"), b'p', 0o220),
        ("#w/wdctl", b'w', 0o644),
        ("#$/pci", b'$', dir(0o555)),
        ("#f/fb", b'f', 0o600),
    ] {
        let n = path_call(&mut page, STATH, path.as_bytes(), [at, 512]);
        let stat = ninep::Stat::decode(&page[512..512 + n as usize]).expect("a record");
        assert_eq!((stat.ty, stat.dev, stat.mode), (letter.into(), 0, mode), "{path}");
        let is_listed = path.rsplit_once('/').is_some_and(|(dir, _)| dir == "/dev" || dir == "/fd");
        if is_listed {
            let (dir, name) = path.rsplit_once('/').expect("a directory");
            let fd = path_call(&mut page, OPEN, dir.as_bytes(), [OREAD, 0]);
            let n = dispatch(PREAD, [fd, at, 1536, 0, 0, 0], 0);
            assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);
            let mut left = &page[512..512 + n as usize];
            let mut entry = ninep::Stat::decode(left).expect("a record");
            while entry.name != name {
                left = &left[ninep::record_len(left).expect("a size")..];
                entry = ninep::Stat::decode(left).expect("a record");
            }
            assert_eq!((entry.ty, entry.dev, entry.mode), (letter.into(), 0, mode), "{path}");
        }
    }
    let posted = |page: &mut UserPage| {
        let n = path_call(page, STATH, b"/srv/kernel-file", [at, 512]);
        ninep::Stat::decode(&page[512..512 + n as usize]).expect("a record").mode
    };
    let post = path_call(&mut page, CREATE, b"/srv/kernel-file", [OWRITE | ORCLOSE, 0o664]);
    assert_eq!(posted(&mut page), 0o664);
    assert_eq!(write_call(&mut page, post, b"0"), 1);
    assert_eq!(posted(&mut page), 0o444);
    assert_eq!(dispatch(CLOSE, [post, 0, 0, 0, 0, 0], 0), 0);
    assert_eq!(dispatch(PIPE, [at, 0, 0, 0, 0, 0], 0), 0);
    let n = dispatch(FSTAT, [4, at, 512, 0, 0, 0], 0);
    let stat = ninep::Stat::decode(&page[512..512 + n as usize]).expect("a record");
    assert_eq!((stat.ty, stat.mode), (b'|'.into(), 0o600));
}

/// The `unmount` call takes away the member its first path names, crossed as
/// the bind crossed it, or everything when there is no first path, and says
/// when there is nothing to take.  An empty first path is a bad path, not the
/// lack of one, and takes nothing.
#[test]
fn unmount_takes_away_what_bind_put_there() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    let _fdg = current_process_with(0, &mut page);
    let unmount = |page: &mut UserPage, new: Option<&[u8]>, old: &[u8]| {
        let name = new.unwrap_or(b"");
        page[..name.len()].copy_from_slice(name);
        page[name.len()..name.len() + old.len()].copy_from_slice(old);
        let (at, newlen) = (page.as_ptr() as u64, name.len() as u64);
        let new = if new.is_some() { at } else { 0 };
        dispatch(UNMOUNT, [new, newlen, at + newlen, old.len() as u64, 0, 0], 0)
    };
    assert_eq!(bind_call(&mut page, b"/", b"/bin", MREPL), 0);
    assert_eq!(bind_call(&mut page, b"/dev", b"/bin", MAFTER), 0);
    assert_ne!(path_call(&mut page, OPEN, b"/bin/cons", [OREAD, 0]), ERR);

    assert_eq!(unmount(&mut page, Some(b""), b"/bin"), ERR);
    assert_eq!(crate::proc::current_errstr().as_bytes(), crate::dev::ERR_BADPATH.as_bytes());
    for path in [&b"/bin/cons"[..], b"/bin/tmp"] {
        assert_ne!(path_call(&mut page, OPEN, path, [OREAD, 0]), ERR);
    }

    assert_eq!(unmount(&mut page, Some(b"/dev"), b"/bin"), 0);
    assert_eq!(path_call(&mut page, OPEN, b"/bin/cons", [OREAD, 0]), ERR);
    assert_ne!(path_call(&mut page, OPEN, b"/bin/tmp", [OREAD, 0]), ERR);

    assert_eq!(unmount(&mut page, None, b"/bin"), 0);
    assert_eq!(path_call(&mut page, OPEN, b"/bin/tmp", [OREAD, 0]), ERR);
    for new in [None, Some(&b"/dev"[..])] {
        assert_eq!(unmount(&mut page, new, b"/bin"), ERR);
        assert_eq!(crate::proc::current_errstr().as_bytes(), b"not mounted");
    }
}

/// The error string of the last call that failed.
fn last_error() -> alloc::vec::Vec<u8> {
    crate::proc::current_errstr().as_bytes().to_vec()
}

/// Write `bytes` through `page` to `fd` at its own offset.
fn write_call(page: &mut UserPage, fd: u64, bytes: &[u8]) -> u64 {
    page[..bytes.len()].copy_from_slice(bytes);
    dispatch(PWRITE, [fd, page.as_ptr() as u64, bytes.len() as u64, u64::MAX, 0, 0], 0)
}

/// The bytes of the file at `path`, or `None` when it does not open.
fn contents(page: &mut UserPage, path: &[u8]) -> Option<alloc::vec::Vec<u8>> {
    let fd = path_call(page, OPEN, path, [OREAD, 0]);
    if fd == ERR {
        return None;
    }
    let n = dispatch(PREAD, [fd, page.as_mut_ptr() as u64, page.len() as u64, 0, 0, 0], 0);
    assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);
    Some(page[..n as usize].to_vec())
}

/// A `create` makes a file and a second one empties it, both open with the mode
/// asked for and named by the path.  An `open` with [`OTRUNC`] empties it too,
/// and a `remove` takes it away.
#[test]
fn create_makes_or_empties_a_file() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let refill = [(CREATE, OWRITE), (CREATE, OWRITE), (OPEN, OWRITE | OTRUNC)];
    for (fd, (call, mode)) in refill.into_iter().enumerate() {
        assert_eq!(path_call(&mut page, call, b"/env/v", [mode, 0o666]), fd as u64);
        assert_eq!(path_of(&mut page, fd as u64), b"/env/v");
        assert_eq!(contents(&mut page, b"/env/v").expect("it opens"), b"");
        assert_eq!(write_call(&mut page, fd as u64, b"value"), 5);
        assert_eq!(contents(&mut page, b"/env/v").expect("it opens"), b"value");
        let at = page.as_mut_ptr() as u64;
        assert_eq!(dispatch(PREAD, [fd as u64, at, 1, 0, 0, 0], 0), ERR);
        assert_eq!(last_error(), crate::dev::ERR_BADUSE.as_bytes());
    }
    assert_eq!(path_call(&mut page, CREATE, b"/dev/null", [OWRITE, 0o666]), 3);
    assert_eq!(path_call(&mut page, CREATE, b"/env/w", [OWRITE, 1 << 32]), ERR);
    assert_eq!(contents(&mut page, b"/env/w"), None);

    assert_eq!(path_call(&mut page, REMOVE, b"/env/v", [0, 0]), 0);
    assert_eq!(contents(&mut page, b"/env/v"), None);
    assert_eq!(path_call(&mut page, REMOVE, b"/env/v", [0, 0]), ERR);
    assert_eq!(last_error(), crate::dev::ERR_NOENT.as_bytes());
    assert_eq!(path_call(&mut page, REMOVE, b"/boot", [0, 0]), ERR);
}

/// A `remove` of a file something is mounted on is refused, by either name, and
/// leaves the mount to be undone, after which the file goes.  What is mounted
/// there can go.
#[test]
fn remove_refuses_a_mount_point() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    for path in [b"/env/new", b"/env/old"] {
        let fd = path_call(&mut page, CREATE, path, [OWRITE, 0]);
        assert_eq!(write_call(&mut page, fd, path), 8);
    }
    assert_eq!(bind_call(&mut page, b"/env/new", b"/env/old", MREPL), 0);
    for path in [&b"/env/old"[..], b"#e/old", b"/env"] {
        assert_eq!(path_call(&mut page, REMOVE, path, [0, 0]), ERR);
        assert_eq!(last_error(), b"is a mount point");
    }
    assert_eq!(contents(&mut page, b"/env/old").expect("it opens"), b"/env/new");
    assert_eq!(path_call(&mut page, REMOVE, b"/env/new", [0, 0]), 0);
    page[..8].copy_from_slice(b"/env/old");
    assert_eq!(dispatch(UNMOUNT, [0, 0, page.as_ptr() as u64, 8, 0, 0], 0), 0);
    assert_eq!(contents(&mut page, b"/env/old").expect("it opens"), b"/env/old");
    assert_eq!(path_call(&mut page, REMOVE, b"/env/old", [0, 0]), 0);
}

/// A file opened with [`ORCLOSE`] goes with the last descriptor that names it:
/// neither the close of one after a `dup`, nor the end of a process that
/// shares the group, nor a copy of the group removes it.  An open that finds no
/// free descriptor closes it at once.
#[test]
fn remove_on_close_waits_for_the_last_descriptor() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let fdg = current_process_with(0, &mut page);
    let there = |page: &mut UserPage| contents(page, b"/env/v").is_some();
    let close = |fd| assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);

    assert_eq!(path_call(&mut page, CREATE, b"/env/v", [OWRITE | ORCLOSE, 0]), 0);
    assert_eq!(dispatch(DUP, [0, u64::MAX, 0, 0, 0, 0], 0), 1);
    close(0);
    assert!(there(&mut page));
    let copy = crate::fd::FdGroup::copy(&fdg).expect("there is memory");
    close(1);
    assert!(there(&mut page));
    drop(copy.clone());
    assert!(there(&mut page));
    drop(copy);
    assert!(!there(&mut page));

    for _ in 0..crate::fd::NFD {
        assert_ne!(path_call(&mut page, OPEN, b"/dev/null", [OREAD, 0]), ERR);
    }
    assert_eq!(path_call(&mut page, CREATE, b"/env/v", [OWRITE | ORCLOSE, 0]), ERR);
    close(0);
    assert!(!there(&mut page));
}

/// Two opens of one file, one with [`OCEXEC`]: an exec closes that descriptor
/// and leaves the other and a `dup` of the closed one.  With [`ORCLOSE`] too,
/// the file goes when the exec closes the descriptor.
#[test]
fn an_exec_closes_by_the_descriptor() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let fdg = current_process_with(0, &mut page);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/null", [OREAD | OCEXEC, 0]), 0);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/null", [OREAD, 0]), 1);
    assert_eq!(dispatch(DUP, [0, u64::MAX, 0, 0, 0, 0], 0), 2);
    assert_eq!(path_call(&mut page, CREATE, b"/env/v", [OWRITE | ORCLOSE | OCEXEC, 0]), 3);
    assert_eq!(fdg.get(0).expect("it is open").mode(), Some(OREAD));
    assert_eq!(fdg.get(3).expect("it is open").mode(), Some(OWRITE | ORCLOSE));

    assert!(contents(&mut page, b"/env/v").is_some());
    fdg.close_on_exec();
    assert!((0..4).map(|fd| fdg.get(fd).is_ok()).eq([false, true, true, false]));
    assert!(contents(&mut page, b"/env/v").is_none());
}

/// An open of a file of `/fd` with [`OCEXEC`] marks the new descriptor and not
/// the one it was opened from, though they share the Chan.
#[test]
fn an_open_of_a_descriptor_marks_only_the_new_one() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(64);
    let fdg = current_process_with(0, &mut page);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/null", [OREAD, 0]), 0);
    assert_eq!(path_call(&mut page, OPEN, b"/fd/0", [OREAD | OCEXEC, 0]), 1);
    let (old, new) = (fdg.get(0).expect("it is open"), fdg.get(1).expect("it is open"));
    assert!(alloc::sync::Arc::ptr_eq(&old, &new));
    fdg.close_on_exec();
    assert_eq!((fdg.get(0).is_ok(), fdg.get(1).is_ok()), (true, false));
}

/// A buffer of any length is all zero, whatever was in its memory before.
#[test]
fn a_bounce_buffer_holds_nothing_old() {
    for len in (0..100).chain([IOUNIT - 1, IOUNIT, IOUNIT + 1]) {
        drop(std::vec![0xa5_u8; len]);
        let buf = bounce_buffer(len).unwrap();
        assert!(buf.len() == len && buf.iter().all(|&byte| byte == 0), "{len} bytes");
    }
}
