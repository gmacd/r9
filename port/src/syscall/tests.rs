use super::*;

/// Only [`RFPROC`] names the calls [`rfork`] makes, and [`RFNOWAIT`],
/// [`RFFDG`], [`RFCFDG`], [`RFNAMEG`] and [`RFCNAMEG`] may come beside
/// it: no flags at all, [`RFNOWAIT`] alone, [`RFPROC`] with any other
/// flag beside it, and [`RFNAMEG`] with [`RFCNAMEG`] together are
/// refused.
#[test]
fn rfork_flags_take_rfork_and_the_group_flags() {
    assert!(rfork_flags_ok(RFPROC));
    assert!(rfork_flags_ok(RFPROC | RFNOWAIT));
    assert!(rfork_flags_ok(RFPROC | RFFDG));
    assert!(rfork_flags_ok(RFPROC | RFCFDG));
    assert!(rfork_flags_ok(RFPROC | RFNAMEG));
    assert!(rfork_flags_ok(RFPROC | RFCNAMEG));
    assert!(rfork_flags_ok(RFPROC | RFNOWAIT | RFFDG | RFCFDG | RFNAMEG));

    assert!(!rfork_flags_ok(0));
    assert!(!rfork_flags_ok(RFNOWAIT));
    assert!(!rfork_flags_ok(RFPROC | 1));
    assert!(!rfork_flags_ok(RFPROC | (1 << 1)));
    assert!(!rfork_flags_ok(RFPROC | RFNAMEG | RFCNAMEG));
    assert!(!rfork_flags_ok(u64::MAX));
}

/// The wait message is the pid in decimal, a space, and the reason's
/// bytes, and its length is what the call returns.
#[test]
fn await_message_is_pid_space_reason() {
    let reason = crate::proc::DeathReason::from_bytes(b"one");
    let mut msg = [0u8; AWAIT_MSG_LEN];
    assert_eq!(format_await(5, &reason, &mut msg), Some(5));
    assert_eq!(&msg[..5], b"5 one");

    let long = crate::proc::DeathReason::from_bytes(&[b'x'; crate::proc::DEATH_REASON_LEN]);
    let mut msg = [0u8; AWAIT_MSG_LEN];
    let n = format_await(1234567890, &long, &mut msg).expect("the message fits");
    assert_eq!(n, "1234567890 ".len() + crate::proc::DEATH_REASON_LEN);
    assert!(msg.starts_with(b"1234567890 "));
}

/// A wait message that does not fit in the buffer is refused, so the
/// call returns -1 rather than write part of it.
#[test]
fn await_message_that_does_not_fit_is_refused() {
    let reason = crate::proc::DeathReason::from_bytes(b"one");
    let mut msg = [0u8; 4];
    assert_eq!(format_await(5, &reason, &mut msg), None);
}

/// A seek sets the offset from where [`SEEK_SET`] says, moves it by
/// the signed [`SEEK_CUR`] offset and refuses to go before the start
/// or to overflow the offset, and fails for a negative [`SEEK_SET`]
/// offset and for any other whence, the end of a file having no
/// length to measure from.
#[test]
fn seek_moves_from_where_whence_says() {
    assert_eq!(seek_from(10, 3, SEEK_SET), Ok(3));
    assert_eq!(seek_from(10, 0, SEEK_SET), Ok(0));
    assert_eq!(seek_from(10, 2, SEEK_CUR), Ok(12));
    assert_eq!(seek_from(10, -2, SEEK_CUR), Ok(8));
    assert_eq!(seek_from(10, 0, SEEK_CUR), Ok(10));

    assert_eq!(seek_from(10, -1, SEEK_SET), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(0, -1, SEEK_CUR), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(0, i64::MIN, SEEK_CUR), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(u64::MAX, 1, SEEK_CUR), Err(crate::dev::ERR_BADARG));
    assert_eq!(seek_from(10, 0, SEEK_END), Err(crate::dev::ERR_UNSUPPORTED));
    assert_eq!(seek_from(10, 0, 9), Err(crate::dev::ERR_BADARG));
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

/// Make a user process current, with a descriptor group holding `used` open
/// files and one writable page of its memory at the address of `page`.
fn current_process_with(used: usize, page: &mut [u8]) -> alloc::sync::Arc<crate::fd::FdGroup> {
    use crate::segment::{Kind, Perms, Segment, Segments};

    crate::proc::reset_for_test();
    let fdg = alloc::sync::Arc::new(crate::fd::FdGroup::new());
    let null = crate::namespace::lookup(&crate::namespace::boot(), b"/dev/null", true)
        .expect("the null file walks");
    for _ in 0..used {
        fdg.alloc(&null).expect("a free descriptor");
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
    let mut page = [0u8; 64];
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
    let mut page = [0u8; 64];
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
fn path_call(page: &mut [u8], number: u64, path: &[u8], rest: [u64; 2]) -> u64 {
    page[..path.len()].copy_from_slice(path);
    let at = page.as_ptr() as u64;
    dispatch(number, [at, path.len() as u64, rest[0], rest[1], 0, 0], 0)
}

/// Bind `new` onto `old` with `flags`, both written to `page`.
fn bind_call(page: &mut [u8], new: &[u8], old: &[u8], flags: u64) -> u64 {
    page[..new.len()].copy_from_slice(new);
    page[new.len()..new.len() + old.len()].copy_from_slice(old);
    let at = page.as_ptr() as u64;
    let (newlen, oldlen) = (new.len() as u64, old.len() as u64);
    dispatch(BIND, [at, newlen, at + newlen, oldlen, flags, 0], 0)
}

/// The path `fd2path` gives for `fd`, through `page`.
fn path_of(page: &mut [u8], fd: u64) -> alloc::vec::Vec<u8> {
    let n = dispatch(FD2PATH, [fd, page.as_mut_ptr() as u64, page.len() as u64, 0, 0, 0], 0);
    page[..n as usize].to_vec()
}

/// Two opens of a mount point have an offset each: the second reads the
/// directory from its start after the first has read it to the end.
#[test]
fn opens_of_a_mount_point_have_their_own_offsets() {
    let _lock = crate::proc::lock_for_test();
    let mut page = [0u8; 1024];
    let _fdg = current_process_with(0, &mut page);
    let first = path_call(&mut page, OPEN, b"/dev", [OREAD, 0]);
    let second = path_call(&mut page, OPEN, b"/dev", [OREAD, 0]);
    assert_eq!((first, second), (0, 1));

    let (buf, len) = (page.as_mut_ptr() as u64, page.len() as u64);
    let read = |fd| dispatch(PREAD, [fd, buf, len, u64::MAX, 0, 0], 0);
    let n = read(first);
    assert!(n != 0 && n != ERR);
    assert_eq!(read(first), 0);
    assert_eq!(read(second), n);
}

/// The name of the current directory is the path that reached it, so a
/// relative open below a bind and below a `#` name finds the file, and a
/// `..` stops at the root of the device.
#[test]
fn a_relative_path_follows_the_name_that_reached_the_directory() {
    let _lock = crate::proc::lock_for_test();
    let mut page = [0u8; 1024];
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
