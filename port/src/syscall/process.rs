use super::*;
use crate::proc::{Space, Waited};

/// End the running process by `end` with the message at `msg` as the reason its
/// parent collects: `msg` is a pointer and `len` its byte length, and the
/// kernel keeps at most [`EXITS_MSG_LEN`] bytes of the message, so a longer
/// one is cut, at a whole character.  A length of zero is an
/// empty message, which is success, whatever the pointer; a range that
/// fails the checked user memory access ends the process with
/// `sys: bad address`.  This never returns.
pub(super) fn exits(msg: u64, len: u64, end: fn(crate::proc::DeathReason) -> !) -> u64 {
    let mut buf = [0u8; EXITS_MSG_LEN + 1];
    let len = len.min(buf.len() as u64) as usize;
    let message = &mut buf[..len];
    if len > 0 && crate::umem::copy_in(msg as usize, message).is_err() {
        crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad address"));
    }
    end(exits_reason(message))
}

/// The reason that a process ends with whose message for [`exits`] starts with `message`,
/// which has a byte more than is kept if there is one.
pub(super) fn exits_reason(message: &[u8]) -> crate::proc::DeathReason {
    crate::proc::DeathReason::from_bytes(crate::proc::cut(message, EXITS_MSG_LEN))
}

/// Make a child of the running process with `flags`, from the machine's
/// handle `frame` to the trap frame of this call, returning the child's
/// pid, or [`ERR`] when the flags are not the ones [`rfork`] knows or the
/// child cannot be made: on the second, everything made so far is freed.  Without
/// [`RFPROC`] it makes no child, changes the process's own groups, as
/// [`regroup`](crate::proc::regroup) says, and returns 0.
///
/// With [`RFMEM`] the child has the memory of the caller, and starts at `entry` with `arg`, on a new
/// stack of `stack_len` bytes.  Without it those three mean nothing.
pub(super) fn rfork(flags: u64, thread: Thread, frame: usize) -> u64 {
    if !rfork_flags_ok(flags) {
        return failed("bad flags");
    }
    if flags & RFPROC == 0 {
        return match crate::proc::regroup(flags) {
            Ok(()) => 0,
            Err(err) => failed(err),
        };
    }
    let child = if flags & RFMEM != 0 {
        crate::proc::rfork_thread(flags, thread)
    } else {
        crate::proc::rfork(flags, frame)
    };
    match child {
        Ok(pid) => pid as u64,
        Err(err) => failed(err),
    }
}

/// Whether `flags` names the calls [`rfork`] makes: one or more of [`RFPROC`],
/// [`RFNOTEG`], [`RFFDG`], [`RFCFDG`], [`RFNAMEG`], [`RFCNAMEG`], [`RFENVG`] and
/// [`RFCENVG`], with [`RFNOWAIT`] and [`RFMEM`] only beside [`RFPROC`], and for no group both its
/// copy and its fresh start.
pub(super) fn rfork_flags_ok(flags: u64) -> bool {
    const GROUPS: u64 = RFFDG | RFCFDG | RFNAMEG | RFCNAMEG | RFENVG | RFCENVG;
    let both = |copy, clean| flags & copy != 0 && flags & clean != 0;
    let of_child = if flags & RFPROC != 0 { RFPROC | RFNOWAIT | RFMEM } else { 0 };
    flags != 0
        && flags & !(of_child | RFNOTEG | GROUPS) == 0
        && !both(RFFDG, RFCFDG)
        && !both(RFNAMEG, RFCNAMEG)
        && !both(RFENVG, RFCENVG)
}

/// Wait for any child of the running process to exit and write the wait
/// message `<pid> <message>` — the pid in decimal, a space, and the
/// child's message — into the caller's buffer at `buf`, a pointer, and
/// `len` its byte length, returning the message's length; [`ERR`] when
/// the caller has no children, the wait is interrupted, the message does not fit in the buffer, or
/// the buffer fails the checked copy-out.  As much of the buffer as a message can need is
/// checked writable before any child is collected, so a bad pointer loses nothing;
/// a buffer that is valid but too short for the message still loses the
/// message, as Plan 9's `await` does: the child's death is collected and
/// the call comes back [`ERR`].
pub(super) fn r#await(buf: u64, len: u64) -> u64 {
    if let Err(err) = crate::umem::check_writable(buf as usize, (len as usize).min(AWAIT_LEN)) {
        return failed(err);
    }
    let ended = match crate::proc::wait_ended(0) {
        Ok(ended) => ended,
        Err(err) => return failed(err),
    };
    let mut msg = [0u8; AWAIT_LEN];
    let Some(n) = format_await(&ended, &mut msg) else {
        return failed("message too long");
    };
    if (len as usize) < n {
        return failed("buffer too small");
    }
    match crate::umem::copy_out(buf as usize, &msg[..n]) {
        Ok(()) => n as u64,
        Err(err) => failed(err),
    }
}

/// Write the wait message of `ended` into `dst`, as [`AWAIT`] says, and return its length, or
/// `None` when it does not fit.
pub(super) fn format_await(ended: &crate::proc::Ended, dst: &mut [u8]) -> Option<usize> {
    let [user, system, real] = ended.spent.in_ms();
    let numbers = format_args!("{} {user} {system} {real} ", ended.pid);
    let numbers = crate::dev::Text::<{ 4 * 21 }>::format(numbers);
    let quoted = ended.reason.as_bytes().iter().flat_map(|&byte| {
        let times = if byte == b'\'' { 2 } else { 1 };
        core::iter::repeat_n(byte, times)
    });
    let quote = || core::iter::once(b'\'');
    let message = numbers.as_bytes().iter().copied().chain(quote()).chain(quoted).chain(quote());
    let mut len = 0;
    for byte in message {
        *dst.get_mut(len)? = byte;
        len += 1;
    }
    Some(len)
}

/// Move the running process's data segment end to `new_top`, returning 0 or
/// [`ERR`]: the checked bounds and the page ranges to map or unmap come from
/// [`Layout::brk_move`](crate::proc::Layout::brk_move), the machine maps the growing pages eagerly
/// one page at a time and unmaps and frees the shrinking ones, and the
/// segment's end is set only once the pages are in place.  A grow that runs
/// out partway, when no process that is kept after a fault is left to end, frees the pages mapped
/// so far and changes nothing.  A shrink cannot fail: the range it unmaps is always fully mapped, every accepted
/// move leaving the data segment mapped up to its end and no other path
/// unmapping its pages, so the unmap check is a guard rather than a failure
/// path.
pub(super) fn brk(new_top: u64) -> u64 {
    let Some(space) = crate::proc::current_space() else {
        return failed("bad brk");
    };
    space.change(|| move_brk(&space, new_top as usize)).map_or_else(failed, |()| 0)
}

/// Do [`brk`] in `space`, which nobody else changes.
fn move_brk(space: &Space, new_top: usize) -> crate::Result<()> {
    let mv = space.with_layout(|layout| layout.brk_move(new_top)).map_err(|_| "bad brk")?;
    let aspace = space.aspace();
    let perms = crate::segment::Perms::of(crate::segment::Kind::Bss);
    if let Some((base, end)) = mv.grow() {
        let mut va = base;
        while va < end {
            let map = || {
                let is_mapped =
                    crate::arch::aspace_map(aspace, va, crate::mem::PAGE_SIZE_4K, perms);
                is_mapped.then_some(()).ok_or(crate::dev::ERR_NOMEM)
            };
            if crate::proc::with_room(map).is_err() {
                crate::arch::aspace_unmap(aspace, base, va - base);
                return Err(crate::dev::ERR_NOMEM);
            }
            va += crate::mem::PAGE_SIZE_4K;
        }
    }
    if let Some((base, end)) = mv.shrink()
        && !crate::arch::aspace_unmap(aspace, base, end - base)
    {
        return Err("bad brk");
    }
    space.set_bss_top(mv.top);
    Ok(())
}

/// Map the memory of the open file `fd` in the running process, to write too when the
/// descriptor is open for that, and return its address or [`ERR`].
pub(super) fn segattach(fd: u64) -> u64 {
    let attach = || {
        let chan = crate::proc::current_fds().ok_or(crate::dev::ERR_BADFD)?.get(fd)?;
        let memory = crate::dev::memory(&chan)?;
        let write = chan.check_writable().is_ok();
        crate::proc::with_room(|| crate::proc::attach(memory.clone(), write))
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

/// Sleep while the word at `addr` is `old`, until the time `deadline`, and return how that ended.
pub(super) fn wait_word(addr: u64, old: u64, deadline: u64) -> u64 {
    match crate::proc::wait_word(addr as usize, old as u32, deadline) {
        Ok(Waited::Woken) => WOKEN,
        Ok(Waited::Changed) => CHANGED,
        Ok(Waited::TimedOut) => TIMED_OUT,
        Err(err) => failed(err),
    }
}

/// Wake up to `count` of those that wait for the word at `addr`, and return how many.
pub(super) fn wake_word(addr: u64, count: u64) -> u64 {
    crate::proc::wake_word(addr as usize, count as usize).map_or_else(failed, |woken| woken as u64)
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
