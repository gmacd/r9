//! The system call path: the numbers of the calls and the dispatch the
//! machine calls with the number and up to six arguments, returning the
//! value for the user's x0.
//!
//! The numbers come from `lib/syscalls.rs`, the one file both this
//! dispatch and the user runtime's stubs include, so the two sides cannot
//! drift apart.
//!
//! The convention on aarch64: the number comes in x8, the arguments in
//! x0-x5, the result in x0, and the call is an `svc #0`.  An unknown
//! number ends the process with `sys: bad syscall`.  Errors return -1;
//! the error string mechanism comes in M5.
//!
//! [`exits`] ends the process with the message it reads from user memory,
//! a pointer and a byte length, as the reason its parent collects, so it
//! never returns; the machine's trap path runs the dispatch with the
//! process's address space loaded, which is what the checked user memory
//! access reads through.  [`rfork`] and the `await` call return their
//! value like any other call.

include!("../../lib/syscalls.rs");

/// The most bytes the `exits` message carries.
const EXITS_MSG_LEN: usize = 64;

/// The value a failed call returns: -1 in the caller's x0.
const ERR: u64 = u64::MAX;

/// The most bytes the `await` wait message `<pid> <message>` carries: the
/// pid in decimal, a space, and a [`DeathReason`](crate::proc::DeathReason)'s
/// whole buffer.
const AWAIT_MSG_LEN: usize = 24 + 1 + crate::proc::DEATH_REASON_LEN;

/// Dispatch the system call `number` with `args`, the arguments in the
/// user's x0-x5, and `frame`, the machine's opaque handle to the trap
/// frame of this call — the frame a call that makes a child builds the
/// child's saved state from — and return the value for the user's x0.  An
/// unknown number ends the process with `sys: bad syscall`, and [`exits`]
/// ends the process with its message, so those two calls do not return;
/// [`rfork`] and the `await` call return their value.
pub fn dispatch(number: u64, args: [u64; 6], frame: usize) -> u64 {
    match number {
        EXITS => exits(args[0], args[1]),
        RFORK => rfork(args[0], frame),
        AWAIT => r#await(args[0], args[1]),
        BRK => brk(args[0]),
        SLEEP => sleep(args[0]),
        NSEC => nsec(),
        _ => unknown(),
    }
}

/// End the running process with the message at `msg` as the reason its
/// parent collects: `msg` is a pointer and `len` its byte length, and the
/// kernel reads at most [`EXITS_MSG_LEN`] bytes of the message from user
/// memory, so a longer message is truncated.  A length of zero is an
/// empty message, which is success, whatever the pointer; a range that
/// fails the checked user memory access ends the process with
/// `sys: bad address`.  This never returns.
fn exits(msg: u64, len: u64) -> u64 {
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
/// child cannot be made: on the second, everything made so far is freed.
fn rfork(flags: u64, frame: usize) -> u64 {
    if !rfork_flags_ok(flags) {
        return ERR;
    }
    match crate::proc::rfork(flags, frame) {
        Ok(pid) => pid as u64,
        Err(_) => ERR,
    }
}

/// Whether `flags` names the calls [`rfork`] makes: [`RFPROC`] set, and
/// nothing but [`RFNOWAIT`] beside it.
fn rfork_flags_ok(flags: u64) -> bool {
    flags & RFPROC != 0 && flags & !(RFPROC | RFNOWAIT) == 0
}

/// Wait for any child of the running process to exit and write the wait
/// message `<pid> <message>` — the pid in decimal, a space, and the
/// child's message — into the caller's buffer at `buf`, a pointer, and
/// `len` its byte length, returning the message's length; [`ERR`] when
/// the caller has no children, the message does not fit in the buffer, or
/// the buffer fails the checked copy-out.  The whole buffer is checked
/// writable before any child is collected, so a bad pointer loses nothing;
/// a buffer that is valid but too short for the message still loses the
/// message, as Plan 9's `await` does: the child's death is collected and
/// the call comes back [`ERR`].
fn r#await(buf: u64, len: u64) -> u64 {
    if crate::umem::check_writable(buf as usize, len as usize).is_err() {
        return ERR;
    }
    let Ok((pid, reason)) = crate::proc::wait(0) else {
        return ERR;
    };
    let mut msg = [0u8; AWAIT_MSG_LEN];
    let Some(n) = format_await(pid, &reason, &mut msg) else {
        return ERR;
    };
    if (len as usize) < n {
        return ERR;
    }
    match crate::umem::copy_out(buf as usize, &msg[..n]) {
        Ok(()) => n as u64,
        Err(_) => ERR,
    }
}

/// Write the wait message `<pid> <message>` — the pid in decimal, a
/// space, and the reason's bytes — into `dst`, and return its length, or
/// `None` when it does not fit.
fn format_await(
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
fn brk(new_top: u64) -> u64 {
    let new_top = new_top as usize;
    let segments = crate::proc::current_segments();
    let Ok(mv) = crate::segment::brk_move(&segments, new_top) else {
        return ERR;
    };
    let Some(aspace) = crate::proc::current_aspace() else {
        return ERR;
    };
    let perms = crate::segment::Perms::of(crate::segment::Kind::Bss);
    if let Some((base, end)) = mv.grow() {
        let mut va = base;
        while va < end {
            if !crate::arch::aspace_map(aspace, va, crate::mem::PAGE_SIZE_4K, perms) {
                crate::arch::aspace_unmap(aspace, base, va - base);
                return ERR;
            }
            va += crate::mem::PAGE_SIZE_4K;
        }
    }
    if let Some((base, end)) = mv.shrink()
        && !crate::arch::aspace_unmap(aspace, base, end - base)
    {
        return ERR;
    }
    crate::proc::set_bss_top(mv.top);
    0
}

/// Put the running process to sleep for `ms` milliseconds, or yield the
/// processor when `ms` is 0, and return 0: the timed sleep ends at the first
/// timer tick at or after the deadline the machine's clock sets.
fn sleep(ms: u64) -> u64 {
    if ms == 0 {
        crate::proc::yield_now();
    } else {
        crate::sleep::sleep_ms(ms);
    }
    0
}

/// The machine's monotonic clock in nanoseconds, the value the `nsec` call
/// returns: there is no real time clock yet, so it counts from boot and says
/// nothing about the time of day.  The user program reads the value as an
/// `i64`.
fn nsec() -> u64 {
    crate::arch::monotonic_ns()
}

/// End the running process with `sys: bad syscall` as the reason its
/// parent collects: the number named no call.  This never returns.
fn unknown() -> u64 {
    crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad syscall"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only [`RFPROC`], with nothing but [`RFNOWAIT`] beside it, names
    /// the calls [`rfork`] makes: no flags at all, [`RFNOWAIT`] alone,
    /// and [`RFPROC`] with any other flag beside it are refused.
    #[test]
    fn rfork_flags_take_rfork_and_rfnowait_only() {
        assert!(rfork_flags_ok(RFPROC));
        assert!(rfork_flags_ok(RFPROC | RFNOWAIT));

        assert!(!rfork_flags_ok(0));
        assert!(!rfork_flags_ok(RFNOWAIT));
        assert!(!rfork_flags_ok(RFPROC | 1));
        assert!(!rfork_flags_ok(RFPROC | RFNOWAIT | (1 << 2)));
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
}
