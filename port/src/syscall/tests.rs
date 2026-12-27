use super::*;

/// Only [`RFPROC`] names the calls [`rfork`] makes, and [`RFNOWAIT`],
/// [`RFFDG`] and [`RFCFDG`] may come beside it: no flags at all,
/// [`RFNOWAIT`] alone, and [`RFPROC`] with any other flag beside it
/// are refused.
#[test]
fn rfork_flags_take_rfork_and_the_fd_flags() {
    assert!(rfork_flags_ok(RFPROC));
    assert!(rfork_flags_ok(RFPROC | RFNOWAIT));
    assert!(rfork_flags_ok(RFPROC | RFFDG));
    assert!(rfork_flags_ok(RFPROC | RFCFDG));
    assert!(rfork_flags_ok(RFPROC | RFNOWAIT | RFFDG | RFCFDG));

    assert!(!rfork_flags_ok(0));
    assert!(!rfork_flags_ok(RFNOWAIT));
    assert!(!rfork_flags_ok(RFPROC | 1));
    assert!(!rfork_flags_ok(RFPROC | (1 << 1)));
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
    let null = crate::devroot::lookup(b"/dev/null").expect("the null file walks");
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
