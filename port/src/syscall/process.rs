use super::*;

/// End the running process with the message at `msg` as the reason its
/// parent collects: `msg` is a pointer and `len` its byte length, and the
/// kernel reads at most [`EXITS_MSG_LEN`] bytes of the message from user
/// memory, so a longer message is truncated.  A length of zero is an
/// empty message, which is success, whatever the pointer; a range that
/// fails the checked user memory access ends the process with
/// `sys: bad address`.  This never returns.
pub(super) fn exits(msg: u64, len: u64) -> u64 {
    if len == 0 {
        crate::proc::user_died(crate::proc::DeathReason::default());
    }
    let len = len.min(EXITS_MSG_LEN as u64) as usize;
    let mut buf = [0u8; EXITS_MSG_LEN];
    let len = match crate::umem::copy_in(msg as usize, &mut buf[..len]) {
        Ok(()) => len,
        Err(_) => crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad address")),
    };
    crate::proc::user_died(crate::proc::DeathReason::from_bytes(&buf[..len]))
}

/// Make a child of the running process with `flags`, from the machine's
/// handle `frame` to the trap frame of this call, returning the child's
/// pid, or [`ERR`] when the flags are not the ones [`rfork`] knows or the
/// child cannot be made: on the second, everything made so far is freed.  With
/// [`RFNOTEG`] alone it makes no child, and returns 0.
pub(super) fn rfork(flags: u64, frame: usize) -> u64 {
    if !rfork_flags_ok(flags) {
        return failed("bad flags");
    }
    if flags & RFPROC == 0 {
        crate::proc::note::start_group();
        return 0;
    }
    match crate::proc::rfork(flags, frame) {
        Ok(pid) => pid as u64,
        Err(err) => failed(err),
    }
}

/// Whether `flags` names the calls [`rfork`] makes: [`RFNOTEG`] alone, or [`RFPROC`]
/// set, and nothing but [`RFNOWAIT`], [`RFNOTEG`], [`RFFDG`], [`RFCFDG`], [`RFNAMEG`],
/// [`RFCNAMEG`], [`RFENVG`] and [`RFCENVG`] beside it, and for no group both
/// its copy and its fresh start.
pub(super) fn rfork_flags_ok(flags: u64) -> bool {
    const GROUPS: u64 = RFFDG | RFCFDG | RFNAMEG | RFCNAMEG | RFENVG | RFCENVG;
    let both = |copy, clean| flags & copy != 0 && flags & clean != 0;
    let has_child = flags & RFPROC != 0 && flags & !(RFPROC | RFNOWAIT | RFNOTEG | GROUPS) == 0;
    (has_child || flags == RFNOTEG)
        && !both(RFFDG, RFCFDG)
        && !both(RFNAMEG, RFCNAMEG)
        && !both(RFENVG, RFCENVG)
}

/// Wait for any child of the running process to exit and write the wait
/// message `<pid> <message>` — the pid in decimal, a space, and the
/// child's message — into the caller's buffer at `buf`, a pointer, and
/// `len` its byte length, returning the message's length; [`ERR`] when
/// the caller has no children, the wait is interrupted, the message does not fit in the buffer, or
/// the buffer fails the checked copy-out.  The whole buffer is checked
/// writable before any child is collected, so a bad pointer loses nothing;
/// a buffer that is valid but too short for the message still loses the
/// message, as Plan 9's `await` does: the child's death is collected and
/// the call comes back [`ERR`].
pub(super) fn r#await(buf: u64, len: u64) -> u64 {
    if crate::umem::check_writable(buf as usize, len as usize).is_err() {
        return failed(crate::dev::ERR_BADADDR);
    }
    let (pid, reason) = match crate::proc::wait(0) {
        Ok(pair) => pair,
        Err(err) => return failed(err),
    };
    let mut msg = [0u8; AWAIT_MSG_LEN];
    let Some(n) = format_await(pid, &reason, &mut msg) else {
        return failed("message too long");
    };
    if (len as usize) < n {
        return failed("buffer too small");
    }
    match crate::umem::copy_out(buf as usize, &msg[..n]) {
        Ok(()) => n as u64,
        Err(_) => failed(crate::dev::ERR_BADADDR),
    }
}

/// Write the wait message `<pid> <message>` — the pid in decimal, a
/// space, and the reason's bytes — into `dst`, and return its length, or
/// `None` when it does not fit.
pub(super) fn format_await(
    pid: crate::proc::Pid,
    reason: &crate::proc::DeathReason,
    dst: &mut [u8],
) -> Option<usize> {
    use core::fmt::Write as _;
    struct MsgWriter<'a> {
        bytes: &'a mut [u8],
        len: usize,
    }
    impl MsgWriter<'_> {
        fn write_bytes(&mut self, bytes: &[u8]) -> core::fmt::Result {
            if self.len + bytes.len() > self.bytes.len() {
                return Err(core::fmt::Error);
            }
            self.bytes[self.len..self.len + bytes.len()].copy_from_slice(bytes);
            self.len += bytes.len();
            Ok(())
        }
    }
    impl core::fmt::Write for MsgWriter<'_> {
        fn write_str(&mut self, s: &str) -> core::fmt::Result {
            self.write_bytes(s.as_bytes())
        }
    }
    let mut writer = MsgWriter { bytes: dst, len: 0 };
    write!(writer, "{pid} ").ok()?;
    writer.write_bytes(reason.as_bytes()).ok()?;
    Some(writer.len)
}

/// Move the running process's data segment end to `new_top`, returning 0 or
/// [`ERR`]: the checked bounds and the page ranges to map or unmap come from
/// [`crate::segment::brk_move`], the machine maps the growing pages eagerly
/// one page at a time and unmaps and frees the shrinking ones, and the
/// segment's end is set only once the pages are in place.  A grow that runs
/// out partway frees the pages mapped so far and changes nothing.  A shrink
/// cannot fail: the range it unmaps is always fully mapped, every accepted
/// move leaving the data segment mapped up to its end and no other path
/// unmapping user pages, so the unmap check is a guard rather than a failure
/// path.
pub(super) fn brk(new_top: u64) -> u64 {
    let new_top = new_top as usize;
    let segments = crate::proc::current_segments();
    let Ok(mv) = crate::segment::brk_move(&segments, new_top) else {
        return failed("bad brk");
    };
    let Some(aspace) = crate::proc::current_aspace() else {
        return failed("bad brk");
    };
    let perms = crate::segment::Perms::of(crate::segment::Kind::Bss);
    if let Some((base, end)) = mv.grow() {
        let mut va = base;
        while va < end {
            if !crate::arch::aspace_map(aspace, va, crate::mem::PAGE_SIZE_4K, perms) {
                crate::arch::aspace_unmap(aspace, base, va - base);
                return failed("bad brk");
            }
            va += crate::mem::PAGE_SIZE_4K;
        }
    }
    if let Some((base, end)) = mv.shrink()
        && !crate::arch::aspace_unmap(aspace, base, end - base)
    {
        return failed("bad brk");
    }
    crate::proc::set_bss_top(mv.top);
    0
}

/// Map the memory of the open file `fd` in the running process, to write too when the
/// descriptor is open for that, and return its address or [`ERR`].
pub(super) fn segattach(fd: u64) -> u64 {
    let attach = || {
        let chan = crate::proc::current_fds().ok_or(crate::dev::ERR_BADFD)?.get(fd)?;
        let memory = crate::dev::memory(&chan)?;
        crate::proc::attach(memory, chan.check_writable().is_ok())
    };
    attach().map_or_else(failed, |base| base as u64)
}

/// Unmap the attached memory that holds `addr`, and return 0 or [`ERR`].
pub(super) fn segdetach(addr: u64) -> u64 {
    crate::proc::detach(addr as usize).map_or_else(failed, |()| 0)
}

/// Put the running process to sleep for `ms` milliseconds, or yield the
/// processor when `ms` is 0, and return 0: the timed sleep ends at the first
/// timer tick at or after the deadline the machine's clock sets, or fails when it
/// is interrupted.
pub(super) fn sleep(ms: u64) -> u64 {
    if ms == 0 {
        crate::proc::yield_now();
    } else if let Err(err) = crate::sleep::sleep_ms(ms) {
        return failed(err);
    }
    0
}

/// Have the process's notes go to the user address `handler`, or have none when that is
/// 0, and return 0.
pub(super) fn notify(handler: u64) -> u64 {
    crate::proc::note::set_handler(handler as usize);
    0
}

/// End the note handler that runs as `how` says, and return the result of what it
/// interrupted, whose registers are in `frame` again, or [`ERR`].
pub(super) fn noted(how: u64, frame: usize) -> u64 {
    crate::proc::note::noted(how, frame).unwrap_or_else(failed)
}

/// The machine's monotonic clock in nanoseconds, the value the `nsec` call
/// returns: there is no real time clock yet, so it counts from boot and says
/// nothing about the time of day.  The user program reads the value as an
/// `i64`.
pub(super) fn nsec() -> u64 {
    crate::arch::monotonic_ns()
}

/// End the running process with `sys: bad syscall` as the reason its
/// parent collects: the number named no call.  This never returns.
pub(super) fn unknown() -> u64 {
    crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad syscall"))
}
