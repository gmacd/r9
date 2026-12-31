//! The system call stubs: the raw calls the kernel's dispatch reads, with
//! the numbers from `lib/syscalls.rs`, the one file the kernel side
//! includes too, so the numbers cannot drift apart between the two sides.
//!
//! The convention on aarch64, the one the kernel's dispatch follows: the
//! number comes in x8, the arguments in x0-x5, the result in x0, and the
//! call is an `svc #0`.

use alloc::vec::Vec;
use core::arch::asm;
use core::fmt::Write;
use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

include!("../../../lib/syscalls.rs");

/// End the program, all processes that share its memory, with `msg` as the reason that the parents
/// collect, and lose any output that is still buffered: programs call [`exits`](crate::exits).
pub(crate) fn exits(msg: &str) -> ! {
    end_with(EXITSALL, msg)
}

/// End this process, and none of those that share its memory, with `msg` as the reason that its
/// parent collects.  Output that is buffered stays there for the others.
pub fn exits_alone(msg: &str) -> ! {
    end_with(EXITS, msg)
}

/// Make the call `number`, one of the two that end a process.  The
/// kernel reads the message from this process's memory, its address in x0
/// and its byte length in x1, at most 64 bytes of it, so a longer message
/// is truncated.  A length of zero is an empty message, which is success.
fn end_with(number: u64, msg: &str) -> ! {
    // SAFETY: the call is the kernel's convention: the number in
    // x8, the message's address in x0 and its length in x1, and an
    // `svc #0`.  The kernel ends the process, so the call does not
    // return; the loop is only for the machine that brings it back
    // anyway.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") number => _,
            in("x0") msg.as_ptr(),
            in("x1") msg.len(),
            options(nostack)
        );
    }
    #[allow(clippy::empty_loop)]
    loop {}
}

/// End the process as one that panicked: its parent collects `panic`, and the kernel records
/// where it was.  Output that is still buffered is lost.
pub(crate) fn trap_panic() -> ! {
    // SAFETY: the instruction traps to the kernel, which ends the process.
    unsafe { asm!("brk #{number}", number = const PANIC_TRAP, options(noreturn, nostack)) }
}

/// What a fork left the caller: the child goes on from the call with 0,
/// the parent with the child's pid.
pub enum Forked {
    /// The caller is the child: a copy of the fork maker, going on from
    /// the call with 0.
    Child,
    /// The caller is the fork maker: it goes on from the call with the
    /// child's pid.
    Parent(u64),
}

/// Make a child of the running process with `flags`: with [`RFPROC`],
/// the child is a copy of the caller.  The child goes on from the call
/// with [`Forked::Child`], the caller with [`Forked::Parent`] holding
/// the child's pid.  A call the kernel refuses — flags it does not know,
/// or no room for the child — comes back as `None`: errors carry no
/// string until the error string mechanism, so there is nothing to say.
/// Buffered output is written first, so that the child has none of it, and an
/// error the parent has reported is not the child's.
///
/// Without [`RFPROC`] there is no child, and the flags change the caller's own groups.
/// `Forked` has no word for that: [`change_groups`](crate::change_groups) is for it.
#[must_use]
pub fn rfork(flags: u64) -> Option<Forked> {
    crate::output::flush();
    rfork_as_it_is(flags)
}

/// Make a child that has this process's memory, and not a copy, and return its pid.  It starts at
/// `entry` with `arg`, on a new stack of `stack_len` bytes or a little more, and ends with the call
/// that ends a process.  `flags` are those of [`rfork`].
///
/// # Safety
/// `entry` and all that it calls may run beside every other process with this memory.  The
/// rest of this library may not yet: neither the heap, nor output, nor errors.
#[must_use]
pub unsafe fn rfork_thread(
    flags: u64,
    entry: extern "C" fn(usize) -> !,
    stack_len: usize,
    arg: usize,
) -> Option<u64> {
    let result;
    // SAFETY: the call is the kernel's convention, and the child doesn't return from it.  The
    // caller answers for what it does.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") RFORK => _,
            inlateout("x0") flags | RFPROC | RFMEM => result,
            in("x1") entry as usize,
            in("x2") stack_len,
            in("x3") arg,
            options(nostack)
        );
    }
    (result != u64::MAX).then_some(result)
}

/// [`rfork`] without a word about buffered output, which the child has too then.
#[must_use]
pub(crate) fn rfork_as_it_is(flags: u64) -> Option<Forked> {
    // SAFETY: the call is the kernel's convention: the `rfork` number in
    // x8, the flags in x0, and an `svc #0`; the result comes back in x0,
    // the same register the flags went in, so it is read as the call's
    // output.
    let result;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") RFORK => _,
            inlateout("x0") flags => result,
            options(nostack)
        );
    }
    match result {
        u64::MAX => None,
        0 => {
            if flags & RFPROC != 0 {
                crate::error::forget_reported();
            }
            Some(Forked::Child)
        }
        pid => Some(Forked::Parent(pid)),
    }
}

/// Wait for any child of the caller to exit, write its wait message, which takes no more than
/// [`AWAIT_LEN`] bytes, into `buf`, and return its length, or `None` when the caller has no
/// children or the call fails.
pub(crate) fn await_message(buf: &mut [u8; AWAIT_LEN]) -> Option<usize> {
    crate::output::flush();
    // SAFETY: the call is the kernel's convention: the `await` number in
    // x8, the buffer's address in x0 and its length in x1, and an `svc
    // #0`; the message's length comes back in x0, the same register the
    // buffer's address went in, so it is read as the call's output.
    let n: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") AWAIT => _,
            inlateout("x0") buf.as_mut_ptr() => n,
            in("x1") buf.len(),
            options(nostack)
        );
    }
    (n != u64::MAX).then_some(n as usize)
}

/// The characters of `bytes`, with a `?` for each byte that is no text.
pub(crate) fn text_of(bytes: &[u8]) -> impl Iterator<Item = char> {
    bytes
        .utf8_chunks()
        .flat_map(|chunk| chunk.valid().chars().chain(chunk.invalid().iter().map(|_| '?')))
}

/// Wait for any child of the caller to exit and write `<pid> <message>` — the pid in decimal, a
/// space, and the child's message — into `buf` as text, returning it; `None` when the caller has
/// no children, or when that does not fit in `buf`.  What is no text in the message is `?`, a
/// byte each, as the child has been collected whatever it said.  [`wait`](crate::wait) has the
/// times as well.
#[must_use]
pub fn await_child(buf: &mut [u8]) -> Option<&str> {
    let mut message = [0; AWAIT_LEN];
    let len = await_message(&mut message)?;
    let waited = crate::Waited::from_message(&mut message[..len])?;
    let mut text = Written { bytes: buf, len: 0 };
    write!(text, "{} ", waited.pid).ok()?;
    text_of(waited.status).try_for_each(|c| text.write_char(c)).ok()?;
    core::str::from_utf8(&text.bytes[..text.len]).ok()
}

/// Text that is written into a buffer, as long as there is room.
struct Written<'a> {
    bytes: &'a mut [u8],
    len: usize,
}

impl Write for Written<'_> {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let room = self.bytes.get_mut(self.len..self.len + text.len());
        room.ok_or(core::fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len += text.len();
        Ok(())
    }
}

unsafe extern "C" {
    static end: u8;
}

/// The current end of the data segment, kept in the library so [`sbrk`] can
/// build on [`brk`]: its initial value is the linker script's `end` symbol —
/// the page-aligned top of the program's data and bss, where the room a
/// [`brk`] grows begins — read on first use, and every move [`brk`] or
/// [`sbrk`] makes updates it.  One process runs this library single-threaded,
/// and a fork copies it, so a plain atomic needs no ordering.
static CURRENT_END: AtomicUsize = AtomicUsize::new(0);

/// The current end of the data segment, reading the `end` symbol into the
/// library on the first call.
fn current_end() -> usize {
    let cur = CURRENT_END.load(Ordering::Relaxed);
    if cur != 0 {
        return cur;
    }
    let end_addr = core::ptr::addr_of!(end) as usize;
    CURRENT_END.store(end_addr, Ordering::Relaxed);
    end_addr
}

/// Set the end of the data segment to `addr`, as the kernel's `brk` call
/// does, returning whether the kernel accepted the move: a move below the
/// segment's initial end, one that would meet the stack or leave the user
/// address space, and one that runs out of memory partway are refused, and
/// change nothing.  A move it accepts updates the end [`sbrk`] builds on.
/// A program that allocates must not move the end below memory the heap has
/// taken.
#[must_use]
pub fn brk(addr: usize) -> bool {
    // SAFETY: the call is the kernel's convention: the `brk` number in x8,
    // the new end in x0, and an `svc #0`; the result comes back in x0, the
    // same register the new end went in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") BRK => _,
            inlateout("x0") addr as u64 => result,
            options(nostack)
        );
    }
    if result != u64::MAX {
        CURRENT_END.store(addr, Ordering::Relaxed);
        true
    } else {
        false
    }
}

/// Move the end of the data segment by `incr` bytes and return the end it
/// moved from — the start of the memory a grow adds — or `None` when the
/// kernel refuses the move, which changes nothing.  The move is [`brk`] to
/// the current end plus `incr`; the library keeps the current end, its
/// initial value the linker script's `end` symbol.  A program that allocates may
/// grow the segment itself, for the heap steps over what it adds, but must not
/// move the end below memory the heap has taken.
#[must_use]
pub fn sbrk(incr: isize) -> Option<usize> {
    let old = current_end();
    let new = old.checked_add_signed(incr)?;
    if !brk(new) {
        return None;
    }
    Some(old)
}

/// Put the process to sleep for at least `ms` milliseconds; 0 yields the
/// processor.  Returns `false` when the sleep was interrupted, which
/// [`errstr`] then says.
pub fn sleep(ms: u64) -> bool {
    crate::output::flush();
    // SAFETY: the call is the kernel's convention: the `sleep` number in
    // x8, the milliseconds in x0, and an `svc #0`; the result comes back in
    // x0, the same register the milliseconds went in, so it is read as the
    // call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") SLEEP => _,
            inlateout("x0") ms => result,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// The machine's monotonic clock in nanoseconds, the kernel's `nsec` call:
/// there is no real time clock yet, so the value counts from boot and says
/// nothing about the time of day.
pub fn nsec() -> i64 {
    // SAFETY: the call is the kernel's convention: the `nsec` number in x8
    // and an `svc #0`; the clock comes back in x0, read as the call's
    // output.  The value is nanoseconds since boot, far below i64::MAX.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") NSEC => _,
            lateout("x0") result,
            options(nostack)
        );
    }
    result as i64
}

/// Open the file the path names with `mode`, returning its new
/// descriptor, or `None` when the kernel refuses: the string [`errstr`]
/// carries says why.
#[must_use]
pub fn open(path: &str, mode: u64) -> Option<u64> {
    // SAFETY: the call is the kernel's convention: the `open` number in
    // x8, the path's address in x0 and its length in x1, the mode in x2,
    // and an `svc #0`; the descriptor comes back in x0, the same register
    // the path's address went in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") OPEN => _,
            inlateout("x0") path.as_ptr() as u64 => result,
            in("x1") path.len(),
            in("x2") mode,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result) }
}

/// Open the file the path names with `mode`, truncated when it exists and
/// otherwise made with the permissions `perm`, where [`DMDIR`](crate::DMDIR)
/// asks for a directory, returning its new descriptor, or `None` when the
/// kernel refuses: the string [`errstr`] carries says why.
#[must_use]
pub fn create(path: &str, mode: u64, perm: u32) -> Option<u64> {
    // SAFETY: the call is the kernel's convention: the `create` number in x8,
    // the path's address in x0 and its length in x1, the mode in x2, the
    // permissions in x3, and an `svc #0`; the descriptor comes back in x0, the
    // same register the path's address went in, so it is read as the call's
    // output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") CREATE => _,
            inlateout("x0") path.as_ptr() as u64 => result,
            in("x1") path.len(),
            in("x2") mode,
            in("x3") perm as u64,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result) }
}

/// Remove the file the path names, returning whether the kernel accepted: the
/// string [`errstr`] carries says why it did not.
#[must_use]
pub fn remove(path: &str) -> bool {
    // SAFETY: the call is the kernel's convention: the `remove` number in x8,
    // the path's address in x0 and its length in x1, and an `svc #0`; the
    // result comes back in x0, the same register the path's address went in,
    // so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") REMOVE => _,
            inlateout("x0") path.as_ptr() as u64 => result,
            in("x1") path.len(),
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Close the descriptor `fd`, returning whether the kernel accepted: a
/// descriptor that names no open file is refused, and the string
/// [`errstr`] carries says why.
#[must_use]
pub fn close(fd: u64) -> bool {
    crate::output::flush();
    // SAFETY: the call is the kernel's convention: the `close` number in
    // x8, the descriptor in x0, and an `svc #0`; the result comes back in
    // x0, the same register the descriptor went in, so it is read as the
    // call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") CLOSE => _,
            inlateout("x0") fd => result,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Read at most `buf.len()` bytes from the file the descriptor `fd`
/// names into `buf`, at `offset` — -1 for the file's own offset, which
/// the read advances — returning the number read, or `None` when the
/// kernel refuses: the string [`errstr`] carries says why.
#[must_use]
pub fn pread(fd: u64, buf: &mut [u8], offset: i64) -> Option<usize> {
    // SAFETY: the call is the kernel's convention: the `pread` number in
    // x8, the descriptor in x0, the buffer's address in x1 and its length
    // in x2, the offset in x3, and an `svc #0`; the number read comes
    // back in x0, the same register the descriptor went in, so it is read
    // as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") PREAD => _,
            inlateout("x0") fd => result,
            in("x1") buf.as_mut_ptr(),
            in("x2") buf.len(),
            in("x3") offset as u64,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result as usize) }
}

/// Write `buf` to the file the descriptor `fd` names, at `offset` — -1
/// for the file's own offset, which the write advances — returning the
/// number written, or `None` when the kernel refuses: the string
/// [`errstr`] carries says why.
#[must_use]
pub fn pwrite(fd: u64, buf: &[u8], offset: i64) -> Option<usize> {
    // SAFETY: the call is the kernel's convention: the `pwrite` number in
    // x8, the descriptor in x0, the buffer's address in x1 and its length
    // in x2, the offset in x3, and an `svc #0`; the number written comes
    // back in x0, the same register the descriptor went in, so it is read
    // as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") PWRITE => _,
            inlateout("x0") fd => result,
            in("x1") buf.as_ptr(),
            in("x2") buf.len(),
            in("x3") offset as u64,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result as usize) }
}

/// Read at most `buf.len()` bytes from the file the descriptor `fd`
/// names into `buf`, at the file's own offset, which the read advances:
/// [`pread`] at -1.
#[must_use]
pub fn read(fd: u64, buf: &mut [u8]) -> Option<usize> {
    pread(fd, buf, -1)
}

/// Write `buf` to the file the descriptor `fd` names, at the file's own
/// offset, which the write advances: [`pwrite`] at -1.  This is one call,
/// and the kernel may take less than the whole buffer; [`write_all`] writes
/// the rest.
#[must_use]
pub fn write(fd: u64, buf: &[u8]) -> Option<usize> {
    pwrite(fd, buf, -1)
}

/// Write the whole of `buf` to the file the descriptor `fd` names, in as
/// many [`write`]s as it takes, returning whether all of it was written: a
/// write that fails, or takes nothing, ends it.
#[must_use]
pub fn write_all(fd: u64, buf: &[u8]) -> bool {
    let mut written = 0;
    while written < buf.len() {
        match write(fd, &buf[written..]) {
            Some(n) if n > 0 => written += n,
            _ => return false,
        }
    }
    true
}

/// Move the offset of the file the descriptor `fd` names by `offset`,
/// measured from where `whence` says — [`SEEK_SET`], [`SEEK_CUR`] or
/// [`SEEK_END`], for a file whose device knows its length — returning the new
/// offset, or `None` when the kernel refuses: the string [`errstr`] carries says why.
#[must_use]
pub fn seek(fd: u64, offset: i64, whence: u64) -> Option<u64> {
    // SAFETY: the call is the kernel's convention: the `seek` number in
    // x8, the descriptor in x0, the offset in x1 and the whence in x2,
    // and an `svc #0`; the new offset comes back in x0, the same register
    // the descriptor went in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") SEEK => _,
            inlateout("x0") fd => result,
            in("x1") offset as u64,
            in("x2") whence,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result) }
}

/// Copy the process's last error string into `buf` and return it as
/// text, or `None` when the kernel refuses or the bytes are not text:
/// the string a failed call set, the reason the call gave.
#[must_use]
pub fn errstr(buf: &mut [u8]) -> Option<&str> {
    // SAFETY: the call is the kernel's convention: the `errstr` number in
    // x8, the buffer's address in x0 and its length in x1, and an `svc
    // #0`; the number copied comes back in x0, the same register the
    // buffer's address went in, so it is read as the call's output.
    let n: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") ERRSTR => _,
            inlateout("x0") buf.as_mut_ptr() as u64 => n,
            in("x1") buf.len(),
            options(nostack)
        );
    }
    if n == u64::MAX {
        return None;
    }
    core::str::from_utf8(&buf[..n as usize]).ok()
}

/// Write the stat record of the file the path names into `buf`,
/// returning its length, or `None` when the kernel refuses: the path is
/// cleaned against the process's current directory, and a buffer too
/// small for the record fails, the string [`errstr`] carries saying why.
/// The record is the 9P2000 one [`ninep::Stat`] encodes and decodes.
#[must_use]
pub fn stat(path: &str, buf: &mut [u8]) -> Option<usize> {
    // SAFETY: the call is the kernel's convention: the `stath` number in
    // x8, the path's address in x0 and its length in x1, the buffer's
    // address in x2 and its length in x3, and an `svc #0`; the record's
    // length comes back in x0, the same register the path's address went
    // in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") STATH => _,
            inlateout("x0") path.as_ptr() as u64 => result,
            in("x1") path.len(),
            in("x2") buf.as_mut_ptr(),
            in("x3") buf.len(),
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result as usize) }
}

/// Write the stat record of the file the descriptor `fd` names into
/// `buf`, returning its length, or `None` when the kernel refuses: the
/// record is the 9P2000 one [`ninep::Stat`] encodes and decodes, as the
/// [`stat`] call's is.
#[must_use]
pub fn fstat(fd: u64, buf: &mut [u8]) -> Option<usize> {
    // SAFETY: the call is the kernel's convention: the `fstat` number in
    // x8, the descriptor in x0, the buffer's address in x1 and its length
    // in x2, and an `svc #0`; the record's length comes back in x0, the
    // same register the descriptor went in, so it is read as the call's
    // output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") FSTAT => _,
            inlateout("x0") fd => result,
            in("x1") buf.as_mut_ptr(),
            in("x2") buf.len(),
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result as usize) }
}

/// Change the stat of the file the path names to `stat`, returning whether the
/// kernel and the file's server accepted: the string [`errstr`] carries says why
/// they did not.  Only the fields that differ from [`ninep::Stat::unchanged`] are
/// changed, so a rename is
///
/// ```ignore
/// let change = Stat { name: "new", ..Stat::unchanged() };
/// wstat("/tmp/old", &change);
/// ```
///
/// A record longer than [`WSTAT_MAX`] or with a NUL in it is refused with
/// `bad length`.
#[must_use]
pub fn wstat(path: &str, stat: &ninep::Stat) -> bool {
    let mut buf = [0u8; WSTAT_MAX];
    let len = encode_change(stat, &mut buf);
    // SAFETY: the call is the kernel's convention: the `wstat` number in x8,
    // the path's address in x0 and its length in x1, the record's address in
    // x2 and its length in x3, and an `svc #0`; the result comes back in x0,
    // the same register the path's address went in, so it is read as the
    // call's output.  The kernel reads no record longer than the buffer.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") WSTAT => _,
            inlateout("x0") path.as_ptr() as u64 => result,
            in("x1") path.len(),
            in("x2") buf.as_ptr(),
            in("x3") len,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Change the stat of the file the descriptor `fd` names to `stat`, as [`wstat`]
/// does, returning whether the kernel and the file's server accepted.  The
/// descriptor may be open in any mode.
#[must_use]
pub fn fwstat(fd: u64, stat: &ninep::Stat) -> bool {
    let mut buf = [0u8; WSTAT_MAX];
    let len = encode_change(stat, &mut buf);
    // SAFETY: the call is the kernel's convention: the `fwstat` number in x8,
    // the descriptor in x0, the record's address in x1 and its length in x2,
    // and an `svc #0`; the result comes back in x0, the same register the
    // descriptor went in, so it is read as the call's output.  The kernel
    // reads no record longer than the buffer.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") FWSTAT => _,
            inlateout("x0") fd => result,
            in("x1") buf.as_ptr(),
            in("x2") len,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Encode `stat` into `buf` and give its length, or, when it does not encode, a
/// length the kernel refuses, so that the error string is the kernel's.
fn encode_change(stat: &ninep::Stat, buf: &mut [u8; WSTAT_MAX]) -> usize {
    stat.encode(buf).unwrap_or(WSTAT_MAX + 1)
}

/// Make the directory the path names the process's current directory,
/// returning whether the kernel accepted: a path that names no
/// directory is refused, and the string [`errstr`] carries says why.
#[must_use]
pub fn chdir(path: &str) -> bool {
    // SAFETY: the call is the kernel's convention: the `chdir` number in
    // x8, the path's address in x0 and its length in x1, and an `svc
    // #0`; the result comes back in x0, the same register the path's
    // address went in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") CHDIR => _,
            inlateout("x0") path.as_ptr() as u64 => result,
            in("x1") path.len(),
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Write the path of the file the descriptor `fd` names into `buf`,
/// returning the number of bytes written, or `None` when the kernel
/// refuses: the path is the absolute name the walk gave the file, and a
/// buffer too short truncates it, as [`errstr`] truncates its string.
#[must_use]
pub fn fd2path(fd: u64, buf: &mut [u8]) -> Option<usize> {
    // SAFETY: the call is the kernel's convention: the `fd2path` number
    // in x8, the descriptor in x0, the buffer's address in x1 and its
    // length in x2, and an `svc #0`; the number written comes back in x0,
    // the same register the descriptor went in, so it is read as the
    // call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") FD2PATH => _,
            inlateout("x0") fd => result,
            in("x1") buf.as_mut_ptr(),
            in("x2") buf.len(),
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result as usize) }
}

/// Put the Chan the descriptor `oldfd` names into the descriptor `newfd`
/// — -1 for the lowest free one — returning the descriptor it took, or
/// `None` when the kernel refuses: a descriptor that was open in the
/// slot closes, and the string [`errstr`] carries says why.
#[must_use]
pub fn dup(oldfd: u64, newfd: i64) -> Option<u64> {
    crate::output::flush();
    // SAFETY: the call is the kernel's convention: the `dup` number in
    // x8, the old descriptor in x0 and the new one in x1, and an `svc
    // #0`; the descriptor taken comes back in x0, the same register the
    // old descriptor went in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") DUP => _,
            inlateout("x0") oldfd => result,
            in("x1") newfd as u64,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some(result) }
}

/// Replace the running process with the program the path names, run with
/// `args` as its arguments, the path being the one before them.  The kernel opens the file, builds
/// the new address space, and enters the program.  On success this
/// never returns: the call comes back only when the kernel refuses — the
/// path names no file, the file is neither an executable image nor a script
/// whose first line, `#!` and a path, names one, or the
/// arguments take more than 512 KiB, with 16 bytes for each — or when there is no memory for the
/// list of them, and the string [`errstr`] carries
/// says why, leaving the process as it was.  Buffered output is written
/// first.
pub fn exec(path: &str, args: &[&str]) {
    crate::output::flush();
    let count = args.len() + 1;
    let mut pairs = Vec::new();
    if pairs.try_reserve_exact(count).is_err() {
        return;
    }
    let all = core::iter::once(path).chain(args.iter().copied());
    pairs.extend(all.map(|arg| [arg.as_ptr() as u64, arg.len() as u64]));
    // SAFETY: the call is the kernel's convention: the `exec` number in
    // x8, the path's address in x0 and its length in x1, the pair array's
    // address in x2 and the argument count in x3, and an `svc #0`; the
    // result comes back in x0 and is dropped, for the call returns only
    // on refusal, which carries no more than [`errstr`] says.  The pair
    // array is this function's own, and stays there for the
    // duration of the call, which is what the kernel reads the pairs
    // through.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") EXEC => _,
            inlateout("x0") path.as_ptr() as u64 => _,
            in("x1") path.len(),
            in("x2") pairs.as_ptr(),
            in("x3") count,
            options(nostack)
        );
    }
}

/// Make a pipe and place its two ends in the process's descriptor group,
/// returning the two descriptors — what one end writes the other reads,
/// both ways — or `None` when the kernel refuses: the string [`errstr`]
/// carries says why, such as a full table of pipes or a group without two
/// free descriptors.
#[must_use]
pub fn pipe() -> Option<(u64, u64)> {
    let mut fds = [0u32; 2];
    // SAFETY: the call is the kernel's convention: the `pipe` number in
    // x8, the buffer's address in x0, and an `svc #0`.  The kernel writes
    // the two descriptors into the buffer as 32-bit integers, and the
    // result comes back in x0, the same register the buffer's address went
    // in, so it is read as the call's output.  The buffer is the caller's
    // own, on its stack, and lives for the duration of the call, which is
    // what the kernel writes the descriptors through.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") PIPE => _,
            inlateout("x0") fds.as_mut_ptr() as u64 => result,
            options(nostack)
        );
    }
    if result == u64::MAX { None } else { Some((fds[0] as u64, fds[1] as u64)) }
}

/// Bind the file `new` names onto the file `old` names under `flag`,
/// returning whether the kernel accepted: [`MREPL`] makes `new` the whole
/// of what `old` names, [`MBEFORE`] and [`MAFTER`] put it before or after
/// what is there, and [`MCREATE`] is stored with the member and has no
/// effect yet.  A file binds only onto a file and a directory only onto
/// a directory, and the string [`errstr`] carries says why a bind is
/// refused.
#[must_use]
pub fn bind(new: &str, old: &str, flag: u64) -> bool {
    // SAFETY: the call is the kernel's convention: the `bind` number in
    // x8, the new path's address in x0 and its length in x1, the old
    // path's address in x2 and its length in x3, the flag in x4, and an
    // `svc #0`; the result comes back in x0, the same register the new
    // path's address went in, so it is read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") BIND => _,
            inlateout("x0") new.as_ptr() as u64 => result,
            in("x1") new.len(),
            in("x2") old.as_ptr(),
            in("x3") old.len(),
            in("x4") flag,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Mount the tree a 9P2000 file server serves through the pipe end `fd` onto
/// `old` under `flag`, returning whether the kernel accepted: [`MREPL`] makes
/// the tree the whole of what `old` names, [`MBEFORE`] and [`MAFTER`] put it
/// before or after what is there, and [`MCREATE`] allows creation.  `afd` is
/// the descriptor to authenticate on, which must be -1, and `aname` names the
/// tree to ask the server for, `None` being the empty name.  The call waits
/// for the server, so the server must be another process, and the string
/// [`errstr`] carries says why a mount is refused.
#[must_use]
pub fn mount(fd: u64, afd: u64, old: &str, flag: u64, aname: Option<&str>) -> bool {
    let pair = aname.map(|name| [name.as_ptr() as u64, name.len() as u64]);
    let aname = pair.as_ref().map_or(core::ptr::null(), |pair| pair.as_ptr());
    // SAFETY: the call is the kernel's convention: the `mount` number in
    // x8, the descriptor in x0, `afd` in x1, the old path's address in x2
    // and its length in x3, the flag in x4, the aname pair's address in x5 —
    // null for the empty name — and an `svc #0`; the result comes back in
    // x0, the same register the descriptor went in, so it is read as the
    // call's output.  The pair is the caller's own, on its stack, and stays
    // there for the duration of the call, which is what the kernel reads it
    // through.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") MOUNT => _,
            inlateout("x0") fd => result,
            in("x1") afd,
            in("x2") old.as_ptr(),
            in("x3") old.len(),
            in("x4") flag,
            in("x5") aname,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Remove from what is mounted on `old` the one member `new` names, or all of
/// it when `new` is `None`, returning whether the kernel accepted: the string
/// [`errstr`] carries says why an unmount is refused.  An empty `new` is a bad
/// path, and one that is a union names its first member.
#[must_use]
pub fn unmount(new: Option<&str>, old: &str) -> bool {
    let (new, newlen) = new.map_or((core::ptr::null(), 0), |new| (new.as_ptr(), new.len()));
    // SAFETY: the call is the kernel's convention: the `unmount` number in
    // x8, the new path's address in x0 and its length in x1, the old path's
    // address in x2 and its length in x3, and an `svc #0`; a null new path
    // is none, which the kernel does not read.  The result comes
    // back in x0, the same register the new path's address went in, so it is
    // read as the call's output.
    let result: u64;
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") UNMOUNT => _,
            inlateout("x0") new as u64 => result,
            in("x1") newlen,
            in("x2") old.as_ptr(),
            in("x3") old.len(),
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Have the kernel enter `handler` for each note, with the address and length of the
/// text, or end the program when it is `None`, as at the start.  The handler runs as
/// [`note`](crate::note) says, and ends with [`noted`].  Programs use
/// [`on_note`](crate::on_note), whose handlers this takes the place of.
pub fn notify(handler: Option<extern "C" fn(*const u8, usize) -> !>) {
    let handler = handler.map_or(0, |handler| handler as usize);
    // SAFETY: the call is the kernel's convention: the `notify` number in x8, the
    // handler's address or 0 in x0, and an `svc #0`; the result comes back in x0, and
    // the call does not fail.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") NOTIFY => _,
            inlateout("x0") handler => _,
            options(nostack)
        );
    }
}

/// End the handler that the kernel entered: with [`NCONT`] the program goes on where
/// the note found it, and with [`NDFLT`] it ends with the note.  This returns only
/// when no handler runs, or `how` is neither.
pub fn noted(how: u64) {
    let _ = try_noted(how);
}

/// Whether the kernel has the program handle a note now.
pub(crate) fn is_handling_note() -> bool {
    const NO_WAY_TO_END: u64 = u64::MAX;
    const { assert!(NO_WAY_TO_END != NCONT && NO_WAY_TO_END != NDFLT) };
    let _ = try_noted(NO_WAY_TO_END);
    errstr(&mut [0; 64]) != Some("no note is being handled")
}

/// Do what [`noted`] says, and give the result when it returns.
fn try_noted(how: u64) -> u64 {
    let result;
    // SAFETY: the call is the kernel's convention: the `noted` number in x8, what to do
    // in x0, and an `svc #0`.  When it does not return, the kernel puts back every
    // register of what the note interrupted.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") NOTED => _,
            inlateout("x0") how => result,
            options(nostack)
        );
    }
    result
}

/// Have the note `alarm` sent to this process in `ms` milliseconds, or never when that
/// is 0, and return the milliseconds that the alarm set before had to go, or 0 when
/// there was none.  There is one alarm, which an exec keeps and a child does not have.
/// One that has gone off but whose note is not sent yet is replaced as any, and had 1 to
/// go.
pub fn alarm(ms: u64) -> u64 {
    let left;
    // SAFETY: the call is the kernel's convention: the `alarm` number in x8, the
    // milliseconds in x0, and an `svc #0`; the result comes back in x0.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") ALARM => _,
            inlateout("x0") ms => left,
            options(nostack)
        );
    }
    left
}

/// Map the memory of the file `fd` names, such as the `data` of a segment of `#g`, and
/// return its address.  The descriptor is open to read, and the memory can be written
/// when it is open to write too, and stays when the descriptor is closed.  Other
/// processes may change it at any time.
#[must_use]
pub fn segattach(fd: u64) -> Option<*mut u8> {
    let base: usize;
    // SAFETY: the call is the kernel's convention: the `segattach` number in x8, the
    // descriptor in x0, and an `svc #0`; the result comes back in x0.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") SEGATTACH => _,
            inlateout("x0") fd => base,
            options(nostack)
        );
    }
    if base == usize::MAX { None } else { Some(core::ptr::with_exposed_provenance_mut(base)) }
}

/// Unmap the attached memory that holds `addr`.  Nothing may use it afterwards.
#[must_use]
pub fn segdetach(addr: *mut u8) -> bool {
    let result: u64;
    // SAFETY: the call is the kernel's convention: the `segdetach` number in x8, the
    // address in x0, and an `svc #0`; the result comes back in x0.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") SEGDETACH => _,
            inlateout("x0") addr.expose_provenance() => result,
            options(nostack)
        );
    }
    result != u64::MAX
}

/// Visit the stat records of the directory the descriptor `fd` names,
/// one [`ninep::Stat`] at a time, decoded from the records the kernel
/// reads through `buf`, and return the number visited, or `None` when
/// the kernel refuses or a record does not decode: the directory is
/// read at its own offset, which the reads advance, until the end, and
/// a record too big for `buf` fails the kernel's read, so `buf` holds
/// at least one record.  A command uses [`Dir`](crate::Dir).
#[must_use]
pub fn read_dir(
    fd: u64,
    buf: &mut [u8],
    mut visit: impl for<'a> FnMut(ninep::Stat<'a>),
) -> Option<usize> {
    let mut count = 0;
    loop {
        let n = pread(fd, buf, -1)?;
        if n == 0 {
            return Some(count);
        }
        let mut pos = 0;
        while pos < n {
            let records = &buf[pos..n];
            visit(ninep::Stat::decode(records).ok()?);
            count += 1;
            pos += ninep::record_len(records).ok()?;
        }
    }
}

/// How [`wait_word`] ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WaitEnd {
    /// By [`wake_word`], or for no reason, so the caller looks at the word again.
    Woken,
    /// The word was another before the sleep.
    Changed,
    TimedOut,
}

/// Sleep while `word` is `old`, until a [`wake_word`] or, if there is one, the time `deadline` of
/// [`nsec`], which can be some 8 ms late.  A note ends the sleep too, with `interrupted`.  Locks
/// are built on this, and programs use those.
pub fn wait_word(
    word: &AtomicU32,
    old: u32,
    deadline: Option<i64>,
) -> Result<WaitEnd, crate::Error> {
    let deadline = deadline.map_or(u64::MAX, |deadline| deadline.max(0) as u64);
    let result: u64;
    // SAFETY: the call is the kernel's convention: the `waitword` number in x8, the address, the
    // value and the deadline in x0 to x2, and an `svc #0`; the result comes back in x0.  The kernel
    // reads the word in one access and writes no memory.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") WAITWORD => _,
            inlateout("x0") word.as_ptr().expose_provenance() => result,
            in("x1") u64::from(old),
            in("x2") deadline,
            options(nostack)
        );
    }
    match result {
        WOKEN => Ok(WaitEnd::Woken),
        CHANGED => Ok(WaitEnd::Changed),
        TIMED_OUT => Ok(WaitEnd::TimedOut),
        _ => Err(crate::last_error()),
    }
}

/// Wake up to `count` of those that sleep in [`wait_word`] at `word`, the first to come first, and
/// return how many.  The caller has changed the word before.  The word is not looked at, so its
/// memory may be gone by now.
pub fn wake_word(word: *const AtomicU32, count: usize) -> usize {
    let result: u64;
    // SAFETY: the call is the kernel's convention: the `wakeword` number in x8, the address and the
    // count in x0 and x1, and an `svc #0`; the result comes back in x0.  The kernel does not touch
    // the word.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x8") WAKEWORD => _,
            inlateout("x0") word.expose_provenance() => result,
            in("x1") count,
            options(nostack)
        );
    }
    if result == u64::MAX { 0 } else { result as usize }
}
