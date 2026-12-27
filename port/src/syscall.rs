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
//! number ends the process with `sys: bad syscall`.  A call that fails
//! returns -1 and sets the process's error string, which the `errstr`
//! call copies out.
//!
//! [`exits`] ends the process with the message it reads from user memory,
//! a pointer and a byte length, as the reason its parent collects, so it
//! never returns; the machine's trap path runs the dispatch with the
//! process's address space loaded, which is what the checked user memory
//! access reads through.  [`rfork`] and the `await` call return their
//! value like any other call.

include!("../../lib/syscalls.rs");

use alloc::sync::Arc;

use crate::chan::Chan;
use crate::qlock::QLock;

/// The most bytes the `exits` message carries.
const EXITS_MSG_LEN: usize = 64;

/// The value a failed call returns: -1 in the caller's x0.
const ERR: u64 = u64::MAX;

/// The most bytes the `await` wait message `<pid> <message>` carries: the
/// pid in decimal, a space, and a [`DeathReason`](crate::proc::DeathReason)'s
/// whole buffer.
const AWAIT_MSG_LEN: usize = 24 + 1 + crate::proc::DEATH_REASON_LEN;

/// The most bytes a read or a write moves through the kernel: the calls
/// read and write the device through a buffer of this size on the kernel
/// stack, and a request longer than it is a short transfer of this many
/// bytes.
const IOUNIT: usize = 8 * 1024;

/// The most bytes the `exec` call reads of an image into its kernel
/// buffer: an image with bytes past the buffer fails.
const EXEC_IMAGE_MAX: usize = 4 * 1024 * 1024;

/// The most bytes the `exec` call's arguments carry between them: the
/// argument bytes the call copies out of the caller's memory.
const EXEC_ARGS_MAX: usize = 8 * 1024;

/// The buffer the `exec` call reads an image into and copies the argument
/// bytes into.
struct ExecBuf {
    image: [u8; EXEC_IMAGE_MAX],
    args: [u8; EXEC_ARGS_MAX],
}

/// The [`ExecBuf`] the `exec` call works in, behind a sleeping lock: the
/// image read may sleep, and a process preempted in the call must not
/// share the buffer with another exec.
static EXEC_BUF: QLock<ExecBuf> =
    QLock::new(ExecBuf { image: [0; EXEC_IMAGE_MAX], args: [0; EXEC_ARGS_MAX] });

/// Dispatch the system call `number` with `args`, the arguments in the
/// user's x0-x5, and `frame`, the machine's opaque handle to the trap
/// frame of this call — the frame a call that makes a child builds the
/// child's saved state from — and return the value for the user's x0.  An
/// unknown number ends the process with `sys: bad syscall`, and [`exits`]
/// ends the process with its message, so those two calls do not return;
/// every other call returns its value, or [`ERR`] with the process's
/// error string set.
pub fn dispatch(number: u64, args: [u64; 6], frame: usize) -> u64 {
    match number {
        EXITS => exits(args[0], args[1]),
        RFORK => rfork(args[0], frame),
        AWAIT => r#await(args[0], args[1]),
        BRK => brk(args[0]),
        SLEEP => sleep(args[0]),
        NSEC => nsec(),
        OPEN => open(args[0], args[1], args[2]),
        CLOSE => close(args[0]),
        PREAD => pread(args[0], args[1], args[2], args[3]),
        PWRITE => pwrite(args[0], args[1], args[2], args[3]),
        SEEK => seek(args[0], args[1], args[2]),
        ERRSTR => errstr(args[0], args[1]),
        STATH => stath(args[0], args[1], args[2], args[3]),
        FSTAT => fstat(args[0], args[1], args[2]),
        CHDIR => chdir(args[0], args[1]),
        FD2PATH => fd2path(args[0], args[1], args[2]),
        DUP => dup(args[0], args[1]),
        EXEC => exec(args[0], args[1], args[2], args[3]),
        _ => unknown(),
    }
}

/// Fail the running process's call: set its error string to `msg` and
/// return [`ERR`], the value a failed call returns.  Every failing call
/// comes back through here, so the `errstr` call always has the last
/// error the process met.
fn failed(msg: &str) -> u64 {
    crate::proc::set_errstr(msg);
    ERR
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
        return failed("bad flags");
    }
    match crate::proc::rfork(flags, frame) {
        Ok(pid) => pid as u64,
        Err(err) => failed(err),
    }
}

/// Whether `flags` names the calls [`rfork`] makes: [`RFPROC`] set, and
/// nothing but [`RFNOWAIT`], [`RFFDG`] and [`RFCFDG`] beside it.
fn rfork_flags_ok(flags: u64) -> bool {
    flags & RFPROC != 0 && flags & !(RFPROC | RFNOWAIT | RFFDG | RFCFDG) == 0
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

/// Open the file the path at `path`, a pointer, and `len` its byte length
/// names, with `mode`, and return the new descriptor, or [`ERR`]: the
/// path is cleaned against the caller's current directory and walked
/// from the root by [`walk_path`], the file's device opens it, and the
/// process's descriptor group takes the Chan.
fn open(path: u64, len: u64, mode: u64) -> u64 {
    let chan = match walk_path(path, len) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    if let Err(err) = crate::dev::open(&chan, mode) {
        return failed(err);
    }
    match crate::proc::current_fds() {
        Some(fdg) => match fdg.alloc(&chan) {
            Ok(fd) => fd as u64,
            Err(err) => failed(err),
        },
        None => failed(crate::dev::ERR_BADFD),
    }
}

/// The Chan of the file the path at `path`, a pointer, and `len` its byte
/// length names: the kernel copies the bytes in, cleans the path against
/// the running process's current directory — a process that holds none,
/// which cleans against `/` — and walks the result from the root.  The
/// path holds at most [`PATH_MAX`](crate::dev::PATH_MAX) bytes, and the
/// clean result cannot rise above `/`, so `..` above the root stays at
/// the root.
fn walk_path(path: u64, len: u64) -> crate::Result<Arc<Chan>> {
    if len == 0 || len > crate::dev::PATH_MAX as u64 {
        return Err(crate::dev::ERR_BADPATH);
    }
    let len = len as usize;
    let mut raw = [0u8; crate::dev::PATH_MAX];
    if crate::umem::copy_in(path as usize, &mut raw[..len]).is_err() {
        return Err(crate::dev::ERR_BADADDR);
    }
    let cwd = crate::proc::current_cwd();
    let dir: &[u8] = match &cwd {
        Some(cwd) => cwd.name(),
        None => b"/",
    };
    let mut clean = [0u8; crate::dev::PATH_MAX];
    let clean = crate::path::clean(&raw[..len], dir, &mut clean)?;
    crate::devroot::lookup(clean)
}

/// Write the stat record of the file the path at `path`, a pointer, and
/// `len` its byte length names — cleaned against the caller's current
/// directory and walked from the root — into the buffer at `buf`, at most
/// the number of bytes in `buflen`, and return the record's length, or
/// [`ERR`]: the device writes the record into a kernel buffer of at most
/// [`RECORD_MAX`](crate::dev::RECORD_MAX) bytes and the call copies what
/// it wrote out, so a buffer too small for the record fails the encode
/// and a bad pointer loses nothing.
fn stath(path: u64, len: u64, buf: u64, buflen: u64) -> u64 {
    let chan = match walk_path(path, len) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    stat_into(&chan, buf, buflen)
}

/// Write the stat record of the file the descriptor `fd` names into the
/// buffer at `buf`, at most the number of bytes in `buflen`, and return
/// the record's length, or [`ERR`]: the call writes the record through
/// [`stat_into`], like the `stath` call.
fn fstat(fd: u64, buf: u64, buflen: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    stat_into(&chan, buf, buflen)
}

/// Write the stat record of the file `chan` names into the buffer at
/// `buf`, at most `buflen` bytes, and return the record's length, or
/// [`ERR`]: the device writes the record into a kernel buffer capped at
/// [`RECORD_MAX`](crate::dev::RECORD_MAX) bytes — the most a record
/// holds — and a buffer smaller than the record fails the device's
/// encode, so the call never copies a partial record out.
fn stat_into(chan: &Arc<Chan>, buf: u64, buflen: u64) -> u64 {
    let len = (buflen as usize).min(crate::dev::RECORD_MAX);
    let mut kbuf = [0u8; crate::dev::RECORD_MAX];
    let n = match crate::dev::stat(chan, &mut kbuf[..len]) {
        Ok(n) => n,
        Err(err) => return failed(err),
    };
    match crate::umem::copy_out(buf as usize, &kbuf[..n]) {
        Ok(()) => n as u64,
        Err(_) => failed(crate::dev::ERR_BADADDR),
    }
}

/// Make the directory the path at `path`, a pointer, and `len` its byte
/// length names — cleaned against the caller's current directory and
/// walked from the root — the caller's current directory, and return 0
/// or [`ERR`]: a path that names no file fails the walk and one that
/// names a file that is not a directory fails the directory check, and
/// the directory the process left drops with the slot's old reference
/// out, as [`set_cwd`](crate::proc::set_cwd) says.
fn chdir(path: u64, len: u64) -> u64 {
    let chan = match walk_path(path, len) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    if !chan.qid().is_dir() {
        return failed(crate::dev::ERR_NOTDIR);
    }
    crate::proc::set_cwd(chan);
    0
}

/// Close the descriptor `fd` and return 0, or [`ERR`] when it names no
/// open file: the Chan leaves the process's descriptor group, and it
/// closes with the group when the last process holding it ends.
fn close(fd: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    match fdg.close(fd) {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// Write the path of the file the descriptor `fd` names into the buffer
/// at `buf`, a pointer, and `len` its byte length, returning the number
/// of bytes written, or [`ERR`]: the path is the name the walk gave the
/// Chan, absolute and whole, truncated to what fits, as the `errstr`
/// call truncates its string.
fn fd2path(fd: u64, buf: u64, len: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let name = chan.name();
    let n = name.len().min(len as usize);
    match crate::umem::copy_out(buf as usize, &name[..n]) {
        Ok(()) => n as u64,
        Err(_) => failed(crate::dev::ERR_BADADDR),
    }
}

/// Put the Chan the descriptor `oldfd` names into the descriptor `newfd`
/// — -1, `u64::MAX`, meaning the lowest free one — and return the
/// descriptor it took, or [`ERR`]: a descriptor that was open in the
/// slot closes, its Chan leaving the slot under the group's lock and
/// dropping after the lock is released, as [`FdGroup::dup`] says.
fn dup(oldfd: u64, newfd: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    match fdg.dup(oldfd, newfd) {
        Ok(fd) => fd as u64,
        Err(err) => failed(err),
    }
}

/// Replace the running process with the program the path at `path`, a
/// pointer, and `len` its byte length names: `argv` points to `argc`
/// pairs of (pointer, length) in the caller's memory, at most
/// [`MAX_ARGS`](crate::proc::MAX_ARGS) arguments carrying at most
/// [`EXEC_ARGS_MAX`] bytes between them.  The call opens the file with
/// [`OEXEC`], reads it through its Chan into the exec buffer — an image
/// with bytes past the buffer fails — parses it and builds the new address
/// space, with the arguments placed at the top of the new stack as an
/// array of (pointer, length) pairs followed by the bytes.  Only when all
/// of that has succeeded does it close the descriptors opened with
/// [`OCEXEC`], replace the process's address space and segments, set the
/// process's name to the last path element, free the old address space,
/// and enter the program with the argument count in x0, the pair array's
/// address in x1, and the stack pointer 16-byte aligned below them; that
/// entry never returns.  Any failure before it returns [`ERR`] with the
/// process's error string set and leaves the caller intact, and a new
/// address space built before a failure is freed.
fn exec(path: u64, len: u64, argv: u64, argc: u64) -> u64 {
    if argc > crate::proc::MAX_ARGS as u64 {
        return failed("too many arguments");
    }
    let argc = argc as usize;
    let chan = match walk_path(path, len) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    if let Err(err) = crate::dev::open(&chan, OEXEC) {
        return failed(err);
    }
    let loaded = match EXEC_BUF.with(|buf| load_exec(buf, &chan, argv, argc)) {
        Ok(loaded) => loaded,
        Err(err) => return failed(err),
    };
    let aspace = loaded.aspace;
    let (entry, sp, entered_argc, entered_argv) =
        (loaded.entry, loaded.sp, loaded.argc, loaded.argv);
    let name = crate::devroot::last_component(chan.name());
    let Some(fdg) = crate::proc::current_fds() else {
        crate::arch::aspace_free(aspace);
        return failed(crate::dev::ERR_BADFD);
    };
    fdg.close_flagged(OCEXEC);
    let old = crate::proc::replace_image(loaded, name);
    drop(chan);
    crate::arch::aspace_free(old);
    crate::arch::aspace_switch(aspace);
    // SAFETY: `aspace_switch` loaded the new address space, and `entry`,
    // `sp` and the pair array at `argv` are the addresses `load_image`
    // placed in it.
    unsafe { crate::arch::enter_user_args(entry, sp, entered_argc, entered_argv) };
    unreachable!("exec entered the program")
}

/// Under the exec lock: copy the caller's argument pairs and their bytes
/// out of user memory, read the image through the Chan into the buffer,
/// and build the new address space from them.  The caller's address space
/// is still loaded, which is what the checked copies read through, and the
/// buffer is the lock's, so no other exec shares it.
fn load_exec(
    buf: &mut ExecBuf,
    chan: &Arc<Chan>,
    argv: u64,
    argc: usize,
) -> crate::Result<crate::proc::Loaded> {
    let pair_len = argc * 2 * core::mem::size_of::<u64>();
    let mut pair_bytes = [0u8; crate::proc::MAX_ARGS * 2 * core::mem::size_of::<u64>()];
    if argc > 0 {
        crate::umem::copy_in(argv as usize, &mut pair_bytes[..pair_len])
            .map_err(|_| crate::dev::ERR_BADADDR)?;
    }
    let mut total = 0usize;
    for i in 0..argc {
        total = total.saturating_add(arg_len(&pair_bytes, i));
    }
    if total > EXEC_ARGS_MAX {
        return Err("too many argument bytes");
    }
    let args_buf: &mut [u8] = &mut buf.args;
    let mut at = 0usize;
    for i in 0..argc {
        let pair = &pair_bytes[i * 2 * core::mem::size_of::<u64>()..];
        let ptr = usize::from_le_bytes(pair[..8].try_into().expect("eight bytes"));
        let len = usize::from_le_bytes(pair[8..16].try_into().expect("eight bytes"));
        crate::umem::copy_in(ptr, &mut args_buf[at..at + len])
            .map_err(|_| crate::dev::ERR_BADADDR)?;
        at += len;
    }
    let mut args: [&[u8]; crate::proc::MAX_ARGS] = [&[]; crate::proc::MAX_ARGS];
    let mut at = 0usize;
    for (i, arg) in args.iter_mut().enumerate().take(argc) {
        let len = arg_len(&pair_bytes, i);
        *arg = &args_buf[at..at + len];
        at += len;
    }
    let n = crate::dev::read(chan, 0, &mut buf.image)?;
    if n == EXEC_IMAGE_MAX {
        let mut probe = [0u8; 1];
        if crate::dev::read(chan, EXEC_IMAGE_MAX as u64, &mut probe)? > 0 {
            return Err("image too large");
        }
    }
    crate::proc::load_image(&buf.image[..n], &args[..argc])
}

/// The length of argument `i` in the copied pair bytes: the second u64 of
/// its pair, little-endian.
fn arg_len(pair_bytes: &[u8], i: usize) -> usize {
    let pair = &pair_bytes[i * 2 * core::mem::size_of::<u64>() + core::mem::size_of::<u64>()..];
    usize::from_le_bytes(pair[..core::mem::size_of::<u64>()].try_into().expect("eight bytes"))
}

/// Read at most `len` bytes from the file the descriptor `fd` names into
/// the buffer at `buf`, returning the number read, or [`ERR`]: an offset
/// of -1 reads at the Chan's own offset and advances it by what the read
/// moved, and any other offset reads there and leaves the Chan's own
/// offset alone, as Plan 9's pread does.  On a directory an explicit
/// offset reads at offset 0 or at the Chan's own offset, the only offsets
/// that keep the record stream aligned, and any other fails.  A request
/// longer than [`IOUNIT`] is a short read of at most that many bytes,
/// which callers that need more loop over.  The whole buffer is checked
/// writable before the device is read, so a bad pointer loses nothing; the
/// device fills an [`IOUNIT`] kernel buffer and the call copies what it
/// read out.
fn pread(fd: u64, buf: u64, len: u64, offset: u64) -> u64 {
    if len == 0 {
        return 0;
    }
    let len = transfer_len(len);
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    if crate::umem::check_writable(buf as usize, len).is_err() {
        return failed(crate::dev::ERR_BADADDR);
    }
    let own = offset as i64 == -1;
    if !own && chan.qid().is_dir() && offset != 0 && offset != chan.offset() {
        return failed(crate::dev::ERR_BADARG);
    }
    let at = if own { chan.offset() } else { offset };
    let mut iobuf = [0u8; IOUNIT];
    let n = match crate::dev::read(&chan, at, &mut iobuf[..len]) {
        Ok(n) => n,
        Err(err) => return failed(err),
    };
    if own {
        chan.advance(n as u64);
    }
    match crate::umem::copy_out(buf as usize, &iobuf[..n]) {
        Ok(()) => n as u64,
        Err(_) => failed(crate::dev::ERR_BADADDR),
    }
}

/// The length a read or write request moves: a request longer than
/// [`IOUNIT`] is a short transfer of at most that many bytes, and the
/// checked copy and the range the device is served are both limited to
/// it, so a larger request short-transfers instead of failing.
fn transfer_len(len: u64) -> usize {
    len.min(IOUNIT as u64) as usize
}

/// Write at most `len` bytes from the buffer at `buf` to the file the
/// descriptor `fd` names, returning the number written, or [`ERR`]: an
/// offset of -1 writes at the Chan's own offset and advances it by what
/// the write moved, and any other offset writes there and leaves the
/// Chan's own offset alone, as Plan 9's pwrite does.  A request longer
/// than [`IOUNIT`] is a short write of at most that many bytes, which
/// callers that need more loop over.  The call copies the bytes in
/// through an [`IOUNIT`] kernel buffer before it asks the device to
/// write them.
fn pwrite(fd: u64, buf: u64, len: u64, offset: u64) -> u64 {
    if len == 0 {
        return 0;
    }
    let len = transfer_len(len);
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let own = offset as i64 == -1;
    let at = if own { chan.offset() } else { offset };
    let mut iobuf = [0u8; IOUNIT];
    if crate::umem::copy_in(buf as usize, &mut iobuf[..len]).is_err() {
        return failed(crate::dev::ERR_BADADDR);
    }
    match crate::dev::write(&chan, at, &iobuf[..len]) {
        Ok(n) => {
            if own {
                chan.advance(n as u64);
            }
            n as u64
        }
        Err(err) => failed(err),
    }
}

/// Move the offset of the file the descriptor `fd` names by `offset`, the
/// signed move, measured from where `whence` says — [`SEEK_SET`] from the
/// start, [`SEEK_CUR`] from the current offset — and return the new
/// offset, or [`ERR`].  On a directory a seek succeeds only as a rewind
/// to offset 0, the only offset that keeps the record stream aligned, and
/// any other move fails.  Seeking from the end of a file needs the file's
/// length, which these devices do not serve, so [`SEEK_END`] fails.
fn seek(fd: u64, offset: u64, whence: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    match seek_from(chan.offset(), offset as i64, whence) {
        Ok(new) => {
            if chan.qid().is_dir() && new != 0 {
                return failed(crate::dev::ERR_BADARG);
            }
            chan.set_offset(new);
            new
        }
        Err(err) => failed(err),
    }
}

/// The offset a seek from `at` by the signed `offset` gives, or an error:
/// [`SEEK_SET`] sets it to `offset`, which must not be negative, and
/// [`SEEK_CUR`] moves it by `offset`, refusing a move before the start or
/// one that would overflow the offset.  [`SEEK_END`] fails: the end of a
/// file has no length to measure from here.  Any other whence is a bad
/// argument.
fn seek_from(at: u64, offset: i64, whence: u64) -> crate::Result<u64> {
    match whence {
        SEEK_SET => {
            if offset < 0 {
                Err(crate::dev::ERR_BADARG)
            } else {
                Ok(offset as u64)
            }
        }
        SEEK_CUR => {
            if offset < 0 {
                let back = offset.unsigned_abs();
                if back > at { Err(crate::dev::ERR_BADARG) } else { Ok(at - back) }
            } else {
                at.checked_add(offset as u64).ok_or(crate::dev::ERR_BADARG)
            }
        }
        SEEK_END => Err(crate::dev::ERR_UNSUPPORTED),
        _ => Err(crate::dev::ERR_BADARG),
    }
}

/// Copy the process's last error string into the buffer at `buf`, a
/// pointer, and `len` its byte length, returning the number of bytes
/// copied, or [`ERR`] when the buffer fails the checked copy-out: the
/// string is truncated to what fits, so a short buffer still gets its
/// bytes.
fn errstr(buf: u64, len: u64) -> u64 {
    let err = crate::proc::current_errstr();
    let bytes = err.as_bytes();
    let n = bytes.len().min(len as usize);
    match crate::umem::copy_out(buf as usize, &bytes[..n]) {
        Ok(()) => n as u64,
        Err(_) => failed(crate::dev::ERR_BADADDR),
    }
}

/// End the running process with `sys: bad syscall` as the reason its
/// parent collects: the number named no call.  This never returns.
fn unknown() -> u64 {
    crate::proc::user_died(crate::proc::DeathReason::from_bytes(b"sys: bad syscall"))
}

#[cfg(test)]
mod tests {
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
}
