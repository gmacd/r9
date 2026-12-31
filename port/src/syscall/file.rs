use super::*;
use crate::chan::Chan;
use alloc::sync::Arc;
use alloc::vec::Vec;

/// The error string for a mount with a descriptor to authenticate on.
pub const ERR_NOAUTH: &str = "no authentication";

/// Open the file the path at `path`, a pointer, and `len` its byte length
/// names, with `mode`, and return the new descriptor, or [`ERR`]: the
/// path is cleaned against the caller's current directory and walked
/// from the root by [`walk_path`], the file's device opens it, and the
/// process's descriptor group takes the Chan.
pub(super) fn open(path: u64, len: u64, mode: u64) -> u64 {
    let opened = walk_path(path, len).and_then(|chan| crate::dev::open(chan, mode & !OCEXEC));
    descriptor_for(opened, mode)
}

/// Make the file the path at `path`, a pointer, and `len` its byte length
/// names, with the permissions `perm`, or open it truncated when it exists, as
/// [`create`](crate::namespace::create) says, and return the new descriptor,
/// or [`ERR`].  With no free descriptor the file stays made, as in Plan 9.
pub(super) fn create(path: u64, len: u64, mode: u64, perm: u64) -> u64 {
    let Ok(perm) = u32::try_from(perm) else {
        return failed(crate::dev::ERR_BADARG);
    };
    let made =
        on_path(path, len, |ns, path| crate::namespace::create(ns, path, mode & !OCEXEC, perm));
    descriptor_for(made, mode)
}

/// Remove the file the path at `path`, a pointer, and `len` its byte length
/// names, as [`remove`](crate::namespace::remove) says, and return 0 or
/// [`ERR`].
pub(super) fn remove(path: u64, len: u64) -> u64 {
    match on_path(path, len, crate::namespace::remove) {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// Put the Chan an open gave in the process's descriptor group and return the
/// descriptor it took, or [`ERR`].  [`OCEXEC`] in the `mode` the open was asked
/// for is kept with the descriptor.
fn descriptor_for(opened: crate::Result<Arc<Chan>>, mode: u64) -> u64 {
    let placed = opened.and_then(|chan| {
        crate::proc::current_fds().ok_or(crate::dev::ERR_BADFD)?.alloc(&chan, mode & OCEXEC != 0)
    });
    match placed {
        Ok(fd) => fd as u64,
        Err(err) => failed(err),
    }
}

/// The Chan of the file the path at `path`, a pointer, and `len` its byte
/// length names, with the final Chan crossed with what is mounted on it:
/// [`walk_ns`](walk_ns) with [`cross_last`](walk_ns) true, as the calls
/// that open, stat, change directory into and execute a file ask.
fn walk_path(path: u64, len: u64) -> crate::Result<Arc<Chan>> {
    walk_ns(path, len, true)
}

/// The Chan of the file the path at `path`, a pointer, and `len` its byte
/// length names, looked up in the running process's name-space group.
/// `cross_last` is [`lookup`](crate::namespace::lookup)'s.
fn walk_ns(path: u64, len: u64, cross_last: bool) -> crate::Result<Arc<Chan>> {
    on_path(path, len, |ns, path| crate::namespace::lookup(ns, path, cross_last))
}

/// Run `f` with the running process's name-space group and the path at `path`,
/// a pointer, and `len` its byte length: the kernel copies the bytes in and
/// cleans them against the process's current directory.  A path holds at most
/// [`PATH_MAX`](crate::dev::PATH_MAX) bytes.
fn on_path<R>(
    path: u64,
    len: u64,
    f: impl FnOnce(&crate::namespace::Nspace, &[u8]) -> crate::Result<R>,
) -> crate::Result<R> {
    let mut raw = [0u8; crate::dev::PATH_MAX];
    on_raw_path(copy_path(path, len, &mut raw)?, f)
}

/// Copy the path at `path`, a pointer, and `len` its byte length into `raw`, and
/// return it as it was given.
pub(super) fn copy_path(
    path: u64,
    len: u64,
    raw: &mut [u8; crate::dev::PATH_MAX],
) -> crate::Result<&[u8]> {
    if len == 0 || len > crate::dev::PATH_MAX as u64 {
        return Err(crate::dev::ERR_BADPATH);
    }
    let raw = &mut raw[..len as usize];
    crate::umem::copy_in(path as usize, raw).map_err(|_| crate::dev::ERR_BADADDR)?;
    Ok(raw)
}

/// Run `f` as [`on_path`] does, with the path `raw` that is in the kernel already.
pub(super) fn on_raw_path<R>(
    raw: &[u8],
    f: impl FnOnce(&crate::namespace::Nspace, &[u8]) -> crate::Result<R>,
) -> crate::Result<R> {
    let cwd = crate::proc::current_cwd();
    let dir: &[u8] = match &cwd {
        Some(cwd) => cwd.name(),
        None => b"/",
    };
    let mut cleaned = [0u8; crate::dev::PATH_MAX];
    let clean = crate::path::clean(raw, dir, &mut cleaned)?;
    f(&crate::proc::current_ns(), clean)
}

/// Write the stat record of the file the path at `path`, a pointer, and
/// `len` its byte length names — cleaned against the caller's current
/// directory and walked from the root — into the buffer at `buf`, at most
/// the number of bytes in `buflen`, and return the record's length, or
/// [`ERR`]: the device writes the record into a kernel buffer of at most
/// [`RECORD_MAX`](crate::dev::RECORD_MAX) bytes and the call copies what
/// it wrote out, so a buffer too small for the record fails the encode
/// and a bad pointer loses nothing.  The record carries the last element of
/// the path as the name, whatever the device calls a file mounted there.
pub(super) fn stath(path: u64, len: u64, buf: u64, buflen: u64) -> u64 {
    let chan = match walk_path(path, len) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let name = crate::devroot::last_component(chan.name());
    stat_into(buf, buflen, |record| crate::dev::stat_as(&chan, name, record))
}

/// Write the stat record of the file the descriptor `fd` names into the
/// buffer at `buf`, at most the number of bytes in `buflen`, and return
/// the record's length, or [`ERR`]: the call writes the record through
/// [`stat_into`], like the `stath` call.  The record carries the file's own
/// name, not the last element of the path that opened it.
pub(super) fn fstat(fd: u64, buf: u64, buflen: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    stat_into(buf, buflen, |record| crate::dev::stat(&chan, record))
}

/// Write the stat record `stat` gives into the buffer at `buf`, at most
/// `buflen` bytes, and return the record's length, or [`ERR`]: `stat`
/// writes the record into a kernel buffer capped at
/// [`RECORD_MAX`](crate::dev::RECORD_MAX) bytes — the most a record
/// holds — and a buffer smaller than the record fails the device's
/// encode, so the call never copies a partial record out.
fn stat_into(buf: u64, buflen: u64, stat: impl FnOnce(&mut [u8]) -> crate::Result<usize>) -> u64 {
    let len = (buflen as usize).min(crate::dev::RECORD_MAX);
    let mut kbuf = [0u8; crate::dev::RECORD_MAX];
    let n = match stat(&mut kbuf[..len]) {
        Ok(n) => n,
        Err(err) => return failed(err),
    };
    match crate::umem::copy_out(buf as usize, &kbuf[..n]) {
        Ok(()) => n as u64,
        Err(err) => failed(err),
    }
}

const _: () = assert!(WSTAT_MAX == crate::dev::RECORD_MAX);

/// Change the stat of the file the path at `path`, a pointer, and `len` its byte
/// length names, resolved as [`stath`] does, to the record of `buflen` bytes at
/// `buf`, and return 0 or [`ERR`].
pub(super) fn wstat(path: u64, len: u64, buf: u64, buflen: u64) -> u64 {
    change_stat(buf, buflen, || walk_path(path, len))
}

/// Change the stat of the file the descriptor `fd` names to the record of
/// `buflen` bytes at `buf`, and return 0 or [`ERR`].  The mode the descriptor was
/// opened with does not matter: whether the caller may is the server's to say, once
/// [`check_change`](crate::devmnt::check_change) has let it ask.
pub(super) fn fwstat(fd: u64, buf: u64, buflen: u64) -> u64 {
    change_stat(buf, buflen, || {
        let chan = crate::proc::current_fds().ok_or(crate::dev::ERR_BADFD)?.get(fd)?;
        crate::devmnt::check_change(&chan).map(|()| chan)
    })
}

/// Change the stat of the file `find` gives to the record of `len` bytes at `buf`,
/// and return 0 or [`ERR`].  The file is looked for once the record is known to be
/// good, so a bad one asks nothing of any device.
fn change_stat(buf: u64, len: u64, find: impl FnOnce() -> crate::Result<Arc<Chan>>) -> u64 {
    let changed = copy_record(buf, len).and_then(|record| crate::dev::wstat(&*find()?, &record));
    match changed {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// Copy in the stat record of `len` bytes at `buf`, at most [`WSTAT_MAX`], and
/// check that it is one whole record and nothing more, whose name is empty, to
/// leave the file's alone, or one a path can hold.  It is kept in the heap, since the device is asked with it still held.
fn copy_record(buf: u64, len: u64) -> crate::Result<Vec<u8>> {
    if len > WSTAT_MAX as u64 {
        return Err(ninep::ERR_BADLEN);
    }
    let mut record = bounce_buffer(len as usize)?;
    crate::umem::copy_in(buf as usize, &mut record).map_err(|_| crate::dev::ERR_BADADDR)?;
    if ninep::record_len(&record)? != record.len() {
        return Err(ninep::ERR_BADLEN);
    }
    let name = ninep::Stat::decode(&record)?.name;
    if !name.is_empty() {
        crate::path::check_elem(name.as_bytes())?;
    }
    Ok(record)
}

/// Make the directory the path at `path`, a pointer, and `len` its byte
/// length names — cleaned against the caller's current directory and
/// walked from the root — the caller's current directory, and return 0
/// or [`ERR`]: a path that names no file fails the walk and one that
/// names a file that is not a directory fails the directory check, and
/// the directory the process left drops with the slot's old reference
/// out, as [`set_cwd`](crate::proc::set_cwd) says.
pub(super) fn chdir(path: u64, len: u64) -> u64 {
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

/// Bind the file the path at `new`, a pointer, and `newlen` its byte
/// length names onto the file the path at `old`, a pointer, and `oldlen`
/// its byte length names, under the flag in `flag`, and return 0 or
/// [`ERR`]: both paths are walked as [`walk_ns`] walks them, `new` crossed
/// with what is mounted on the place it names and `old` not, for it names
/// the mount point, and the process's name-space group takes the mount.
pub(super) fn bind(new: u64, newlen: u64, old: u64, oldlen: u64, flag: u64) -> u64 {
    let new_chan = match walk_ns(new, newlen, true) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let old_chan = match walk_ns(old, oldlen, false) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    match crate::proc::current_ns().bind(&new_chan, &old_chan, flag) {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// The bytes of the (pointer, length) pair the `mount` call finds its tree's
/// name by.
const PAIR_LEN: usize = 16;

/// Mount the tree a file server serves, as [`MOUNT`] says of the arguments, and
/// return 0 or [`ERR`].  The arguments are checked before the server is asked.
/// What is left for the bind to find is a mount table or union with no room, and
/// a server's file on a directory or the other way round: what the server gave is
/// let go of then.  A mount that fails once the server was asked leaves the pipe
/// with the kernel, as one that works does, and it can be mounted from again
/// unless the server broke the protocol.
pub(super) fn mount(args: [u64; 6]) -> u64 {
    match mount_on(args) {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// Do what [`mount`] says.
fn mount_on([fd, afd, old, oldlen, flag, aname]: [u64; 6]) -> crate::Result<()> {
    if afd != u64::MAX {
        return Err(ERR_NOAUTH);
    }
    let mut buf = [0u8; crate::dev::PATH_MAX];
    let aname = copy_name(aname, &mut buf)?;
    let conn = crate::proc::current_fds().ok_or(crate::dev::ERR_BADFD)?.get(fd)?;
    let old = walk_ns(old, oldlen, false)?;
    crate::namespace::check_flags(&old, flag)?;
    let root = crate::devmnt::attach(&conn, aname)?;
    crate::proc::current_ns().bind(&root, &old, flag)
}

/// Copy into `buf` the text of the (pointer, length) pair at `pair`, or give the
/// empty text when `pair` is null.
fn copy_name(pair: u64, buf: &mut [u8]) -> crate::Result<&str> {
    if pair == 0 {
        return Ok("");
    }
    let mut raw = [0u8; PAIR_LEN];
    crate::umem::copy_in(pair as usize, &mut raw).map_err(|_| crate::dev::ERR_BADADDR)?;
    let raw = u128::from_le_bytes(raw);
    let (at, len) = (raw as u64 as usize, (raw >> 64) as usize);
    let text = buf.get_mut(..len).ok_or(crate::dev::ERR_LONGNAME)?;
    crate::umem::copy_in(at, text).map_err(|_| crate::dev::ERR_BADADDR)?;
    core::str::from_utf8(text).map_err(|_| crate::dev::ERR_BADARG)
}

/// Remove from the file the path at `old`, a pointer, and `oldlen` its byte
/// length names what is mounted on it, and return 0 or [`ERR`]: all of it
/// when `new` is a null pointer, and otherwise one member, the file the path
/// at `new`, `newlen` bytes long, names.  An empty `new` that is not null is a
/// bad path.  The paths are walked as [`bind`] walks them, so a directory that
/// was bound names its member; a union that was bound names only its first.
pub(super) fn unmount(new: u64, newlen: u64, old: u64, oldlen: u64) -> u64 {
    let new_chan = match (new != 0).then(|| walk_ns(new, newlen, true)).transpose() {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let old_chan = match walk_ns(old, oldlen, false) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    match crate::proc::current_ns().unmount(new_chan.as_deref(), &old_chan) {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// Close the descriptor `fd` and return 0, or [`ERR`] when it names no
/// open file: the Chan leaves the process's descriptor group, and it
/// closes with the group when the last process holding it ends.
pub(super) fn close(fd: u64) -> u64 {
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
pub(super) fn fd2path(fd: u64, buf: u64, len: u64) -> u64 {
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
        Err(err) => failed(err),
    }
}

/// Put the Chan the descriptor `oldfd` names into the descriptor `newfd`
/// — -1, `u64::MAX`, meaning the lowest free one — and return the
/// descriptor it took, or [`ERR`]: a descriptor that was open in the
/// slot closes, its Chan leaving the slot under the group's lock and
/// dropping after the lock is released, as [`FdGroup::dup`] says.
pub(super) fn dup(oldfd: u64, newfd: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    match fdg.dup(oldfd, newfd) {
        Ok(fd) => fd as u64,
        Err(err) => failed(err),
    }
}

/// Make a pipe and place its two ends in the caller's descriptor group,
/// writing the two descriptors as 32-bit integers into the buffer at `buf`,
/// a pointer, and returning 0 or [`ERR`].  The buffer is checked writable
/// first, and both descriptors are taken in one step, so a call that fails
/// has placed nothing: there is no descriptor to close again, which another
/// process sharing the group could have closed and reused by then.  The
/// check covers the copy out, since only the caller changes its segments.
pub(super) fn pipe(buf: u64) -> u64 {
    let mut out = [0u8; 8];
    if let Err(err) = crate::umem::check_writable(buf as usize, out.len()) {
        return failed(err);
    }
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let (a, b) = match crate::devpipe::make() {
        Ok(ends) => ends,
        Err(err) => return failed(err),
    };
    let (a_fd, b_fd) = match fdg.alloc_pair(&a, &b) {
        Ok(fds) => fds,
        Err(err) => return failed(err),
    };
    out[..4].copy_from_slice(&(a_fd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(b_fd as u32).to_le_bytes());
    match crate::umem::copy_out(buf as usize, &out) {
        Ok(()) => 0,
        Err(err) => failed(err),
    }
}

/// Read at most `len` bytes from the file the descriptor `fd` names into the
/// buffer at `buf`, returning the number read, or [`ERR`]: an offset of -1
/// reads at the Chan's own offset and advances it by what the read moved,
/// one reader of a shared Chan at a time, and any other offset reads there
/// and leaves the Chan's own offset alone, as Plan 9's pread does.  On a
/// directory an explicit offset reads at the Chan's own offset or at offset 0,
/// the only offsets that keep the record stream aligned, and any other fails;
/// a read at 0 takes the directory back to its start, and the Chan's own offset
/// follows what either read.  A connection mounted from is the kernel's, and does
/// not read.  A descriptor opened only for writing does not read.  A
/// request longer than [`IOUNIT`] is a short read of at most
/// that many bytes, which callers that need more loop over.  The whole
/// buffer is checked writable before the device is read, so a bad pointer
/// loses nothing.  A read of nothing asks only the server of a mounted file, and
/// doesn't look at `buf` or wait for a turn; the device fills a kernel buffer from [`bounce_buffer`]
/// and the call copies what it read out.
pub(super) fn pread(fd: u64, buf: u64, len: u64, offset: u64) -> u64 {
    let len = transfer_len(len);
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    if let Err(err) = chan.check_readable() {
        return failed(err);
    }
    if len == 0 && !chan.is_served() {
        return 0;
    }
    if len > 0
        && let Err(err) = crate::umem::check_writable(buf as usize, len)
    {
        return failed(err);
    }
    let mut iobuf = match bounce_buffer(len) {
        Ok(iobuf) => iobuf,
        Err(err) => return failed(err),
    };
    let own = offset as i64 == -1;
    let read = chan.for_process(|| match own {
        true if len > 0 => chan.read_next(&mut iobuf),
        true => chan.read_at(chan.offset(), &mut iobuf),
        false => chan.read_at(offset, &mut iobuf),
    });
    let n = match read {
        Ok(n) => n,
        Err(err) => return failed(err),
    };
    if n == 0 {
        return 0;
    }
    match crate::umem::copy_out(buf as usize, &iobuf[..n]) {
        Ok(()) => n as u64,
        Err(err) => failed(err),
    }
}

/// The length a read or write request moves: a request longer than
/// [`IOUNIT`] is a short transfer of at most that many bytes, and the
/// checked copy and the range the device is served are both limited to
/// it, so a larger request short-transfers instead of failing.
pub(super) fn transfer_len(len: u64) -> usize {
    len.min(IOUNIT as u64) as usize
}

/// A zeroed kernel buffer of `len` bytes for one read or write or one message,
/// from the heap because the kernel stack has no room for it, or
/// an error when the heap has none.  [`Vec::resize`] would clear it a byte at a time.
pub(crate) fn bounce_buffer(len: usize) -> crate::Result<Vec<u8>> {
    let mut buf: Vec<u8> = Vec::new();
    buf.try_reserve_exact(len).map_err(|_| crate::dev::ERR_NOMEM)?;
    // SAFETY: there is room for `len` bytes, and all of them are written before they count.
    unsafe {
        buf.as_mut_ptr().write_bytes(0, len);
        buf.set_len(len);
    }
    Ok(buf)
}

/// Write at most `len` bytes from the buffer at `buf` to the file the
/// descriptor `fd` names, returning the number written, or [`ERR`]: an
/// offset of -1 writes at the Chan's own offset and advances it by what the
/// write moved, each writer of a shared Chan at a range of its own, and any
/// other offset writes there and leaves the Chan's own offset alone, as Plan
/// 9's pwrite does.  A descriptor not opened for writing does not write, nor
/// does a connection mounted from.  A
/// request longer than [`IOUNIT`] is a short write of at
/// most that many bytes, which callers that need more loop over.  The call
/// copies the bytes into a kernel buffer from [`bounce_buffer`] before it
/// asks the device to write them.  A write of nothing goes only to the server of a
/// mounted file, to which it may mean something.
pub(super) fn pwrite(fd: u64, buf: u64, len: u64, offset: u64) -> u64 {
    let len = transfer_len(len);
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    if let Err(err) = chan.check_writable() {
        return failed(err);
    }
    if len == 0 && !chan.is_served() {
        return 0;
    }
    let mut iobuf = match bounce_buffer(len) {
        Ok(iobuf) => iobuf,
        Err(err) => return failed(err),
    };
    if len > 0 && crate::umem::copy_in(buf as usize, &mut iobuf).is_err() {
        return failed(crate::dev::ERR_BADADDR);
    }
    let own = offset as i64 == -1;
    let written = chan.for_process(|| {
        if own { chan.write_next(&iobuf) } else { crate::dev::write(&chan, offset, &iobuf) }
    });
    match written {
        Ok(n) => n as u64,
        Err(err) => failed(err),
    }
}

/// Move the offset of the file the descriptor `fd` names by `offset`, the
/// signed move, measured from where `whence` says — [`SEEK_SET`] from the
/// start, [`SEEK_CUR`] from the current offset, [`SEEK_END`] from the end — and
/// return the new offset, or [`ERR`].  The offset is read and set in one step,
/// so two seeks of a shared Chan both count.  On a directory a seek succeeds
/// only as a rewind to offset 0 from the start, the only offset that keeps the
/// record stream aligned, and any other move fails.  The end is where the device
/// says it is before that step, since the answer may take a sleep: what is
/// appended meanwhile is past the new offset, and a write there replaces it.  A
/// device that knows no length for the file fails [`SEEK_END`].
pub(super) fn seek(fd: u64, offset: u64, whence: u64) -> u64 {
    let Some(fdg) = crate::proc::current_fds() else {
        return failed(crate::dev::ERR_BADFD);
    };
    let chan = match fdg.get(fd) {
        Ok(chan) => chan,
        Err(err) => return failed(err),
    };
    let is_dir = chan.qid().is_dir();
    let end = match whence {
        SEEK_END if is_dir => Err(crate::dev::ERR_BADARG),
        SEEK_END => crate::dev::length(&chan),
        _ => Ok(0),
    };
    let moved = end.and_then(|end| {
        chan.seek(|at| match seek_from(at, end, offset as i64, whence) {
            Ok(new) if is_dir && new != 0 => Err(crate::dev::ERR_BADARG),
            result => result,
        })
    });
    match moved {
        Ok(new) => new,
        Err(err) => failed(err),
    }
}

/// The offset a seek by the signed `offset` gives in a file whose offset is `at`
/// and whose length is `end`, or an error when that is before the start or
/// overflows, or `whence` is not one of the three.
pub(super) fn seek_from(at: u64, end: u64, offset: i64, whence: u64) -> crate::Result<u64> {
    let from = match whence {
        SEEK_SET => 0,
        SEEK_CUR => at,
        SEEK_END => end,
        _ => return Err(crate::dev::ERR_BADARG),
    };
    from.checked_add_signed(offset).ok_or(crate::dev::ERR_BADARG)
}

/// Copy the process's last error string into the buffer at `buf`, a
/// pointer, and `len` its byte length, returning the number of bytes
/// copied, or [`ERR`] when the buffer fails the checked copy-out: the
/// string is truncated to what fits, so a short buffer still gets its
/// bytes.
pub(super) fn errstr(buf: u64, len: u64) -> u64 {
    let err = crate::proc::current_errstr();
    let bytes = err.as_bytes();
    let n = bytes.len().min(len as usize);
    match crate::umem::copy_out(buf as usize, &bytes[..n]) {
        Ok(()) => n as u64,
        Err(err) => failed(err),
    }
}
