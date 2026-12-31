//! What a debugger reads of a process, its registers, its memory, its segments, its open files
//! and the file it runs, and what it writes: the registers and the memory.
//!
//! Registers and memory are read only from a process that is still: asleep, stopped or kept after a
//! fault, and no CPU has it.  Then its registers are at the top of its kernel stack, and it can
//! neither run nor end while the table lock is held.  So each piece is copied in one hold of that
//! lock, a page at most, into a buffer of the kernel, and there is nothing to give back.  Between
//! two pieces it may do both.  Others that have the same memory may run all along, and write what
//! is read, so a piece is not a picture of one moment.
//!
//! Only a [stopped](super::stop) process is written, in the same way.  One that is asleep may be in
//! a call that uses its memory, or that sets a register when it is done.  A page that other spaces
//! have too is copied first, and so is one of text, so that a breakpoint is in one space alone.  Text
//! is written only while no CPU has any process with that memory.
//!
//! What else is told of a process is copied out in one hold too, references to its files among
//! it, which the caller lets go of with no lock held, since that may close them.

use super::info::with_live;
use super::*;
use crate::arch::{
    FpState, Owned, UserRegisters, aspace_copy_out, aspace_write, set_user_registers,
    user_registers,
};
use crate::dev::{ERR_BADADDR, ERR_NOMEM, ERR_PERM};
use crate::mem::PAGE_SIZE_4K;
use crate::namespace::Nspace;
use crate::segment::{MAX_SEGMENTS, Segment};
use core::ops::Range;

/// The error string for registers or memory of a process that is not still.
pub const ERR_RUNNING: &str = "process is running";

/// The error string for the registers of a process that has not been in its program yet, or has
/// none.
pub const ERR_NO_REGISTERS: &str = "process has no registers";

/// The error string for memory that a process had before an exec.
pub const ERR_REPLACED: &str = "process runs another program now";

/// The error string for the file of a process that runs none.
pub const ERR_NO_TEXT: &str = "process has no text";

/// Run `f` with the live process `pid`, or fail when there is none or it is not still.  This
/// holds the table lock.
fn with_still<R>(pid: Pid, f: impl FnOnce(&Proc) -> crate::Result<R>) -> crate::Result<R> {
    with_live(pid, |proc| {
        let is_out = matches!(proc.state, State::Sleeping | State::Stopped | State::Broken);
        if !is_out || proc.cpu.is_some() {
            return Err(ERR_RUNNING);
        }
        f(proc)
    })
}

/// Run `f` with the live process `pid`, or fail when there is none or it is not stopped, or its CPU
/// has not let go of it yet.  This holds the table lock.
fn with_stopped<R>(pid: Pid, f: impl FnOnce(&mut Proc) -> crate::Result<R>) -> crate::Result<R> {
    with_table(|table| {
        let idx = stopped_slot(table, pid)?;
        f(&mut table.procs[idx])
    })
}

/// The slot of the live process `pid`, which must be stopped as [`with_stopped`] says.
fn stopped_slot(table: &Table, pid: Pid) -> crate::Result<usize> {
    let is_it = |proc: &Proc| proc.is_live() && proc.pid == pid;
    let idx = table.procs.iter().position(is_it).ok_or(super::info::ERR_GONE)?;
    match (table.procs[idx].state, table.procs[idx].cpu) {
        (State::Stopped, None) => Ok(idx),
        (State::Stopped, _) => Err(ERR_RUNNING),
        _ => Err(ERR_NOT_STOPPED),
    }
}

/// The kernel stack of `proc`, with the registers of its program at the top.
fn stack_of(proc: &Proc) -> crate::Result<KStackHandle> {
    proc.stack.filter(|_| proc.has_registers).ok_or(ERR_NO_REGISTERS)
}

/// The registers that the process `pid`, which must be still, had when it last left its program.
pub fn registers(pid: Pid) -> crate::Result<UserRegisters> {
    with_still(pid, |proc| stack_of(proc).map(user_registers))
}

/// Have the program of the process `pid`, which must be stopped, go on with `registers`, as
/// [`set_user_registers`] says.
pub fn set_registers(pid: Pid, registers: &UserRegisters) -> crate::Result<()> {
    with_stopped(pid, |proc| {
        set_user_registers(stack_of(proc)?, registers);
        Ok(())
    })
}

/// The floating-point and vector registers of the process `pid`, as [`registers`].
pub fn fp_registers(pid: Pid) -> crate::Result<FpState> {
    with_still(pid, |proc| stack_of(proc).map(|_| proc.fp))
}

/// Have the program of the process `pid`, which must be stopped, go on with `state`.
pub fn set_fp_registers(pid: Pid, state: &FpState) -> crate::Result<()> {
    with_stopped(pid, |proc| {
        proc.fp = *state;
        Ok(())
    })
}

/// Do `piece` for the `len` bytes of a process's memory from `addr` on, a page at most at a time,
/// with an address and which of the bytes are there.  It returns how many of them it did, and where
/// the segment ends.  This returns how many were done in all, up to the end of the first segment or
/// to the first piece that failed, and fails when that was the first of all.
fn in_pieces(
    addr: usize,
    len: usize,
    mut piece: impl FnMut(usize, Range<usize>) -> crate::Result<(usize, usize)>,
) -> crate::Result<usize> {
    let mut end = None;
    let mut done = 0;
    while done < len && end.is_none_or(|end| addr + done < end) {
        let at = addr + done;
        let most = (PAGE_SIZE_4K - at % PAGE_SIZE_4K).min(len - done);
        match piece(at, done..done + most) {
            Ok((len, top)) => {
                done += len;
                end.get_or_insert(top);
            }
            Err(_) if done > 0 => break,
            Err(err) => return Err(err),
        }
    }
    Ok(done)
}

/// The address space of `proc`, whose memory must still be `space`, and the segment there that
/// holds `at`.
fn memory_at(
    proc: &Proc,
    space: Option<SpaceId>,
    at: usize,
) -> crate::Result<(AddrSpace, Segment)> {
    let now = proc.space.as_deref();
    if now.map(Space::number) != space {
        return Err(ERR_REPLACED);
    }
    let now = now.ok_or(ERR_BADADDR)?;
    let segment = now.with_layout(|layout| layout.readable(at).copied());
    Ok((now.aspace(), segment.ok_or(ERR_BADADDR)?))
}

/// Copy the memory `space` of the process `pid`, which must be still, from `addr` on into `buf`, and
/// return how much: up to the end of the segment, or to where it was still no more.  Fails with
/// [`ERR_BADADDR`] when no segment holds `addr` or it is the memory of a device, which a read
/// might change, also when it came there just now, and with [`ERR_REPLACED`] when the process has another space by now.
pub fn read_memory(
    pid: Pid,
    space: Option<SpaceId>,
    addr: usize,
    buf: &mut [u8],
) -> crate::Result<usize> {
    in_pieces(addr, buf.len(), |at, range| {
        let piece = &mut buf[range];
        with_still(pid, |proc| {
            let (aspace, segment) = memory_at(proc, space, at)?;
            let len = piece.len().min(segment.top - at);
            if !aspace_copy_out(aspace, at, &mut piece[..len]) {
                return Err(ERR_BADADDR);
            }
            Ok((len, segment.top))
        })
    })
}

/// Write `bytes` to the memory `space` of the process `pid`, which must be stopped, from `addr` on, and
/// return how many: up to the end of the segment, or to where it could go on no more.  Fails as
/// [`read_memory`] does, and with [`ERR_PERM`] for a segment that is only read and is not text.
/// Text is written only while no CPU has a process with that memory, else this fails with
/// [`ERR_RUNNING`]: a CPU may not run an instruction as it is changed, and sees the new one for
/// sure only after its return from the kernel.
/// When there is no memory for the copy of a page it is tried again [without](with_room) the
/// processes that are kept after a fault.
pub fn write_memory(
    pid: Pid,
    space: Option<SpaceId>,
    addr: usize,
    bytes: &[u8],
) -> crate::Result<usize> {
    let write = |table: &Table, idx: usize, at: usize, piece: &[u8]| {
        let proc = &table.procs[idx];
        let (aspace, segment) = memory_at(proc, space, at)?;
        if segment.kind == Kind::Text {
            if proc.space.as_ref().is_some_and(|space| table.is_running(space)) {
                return Err(ERR_RUNNING);
            }
        } else if !segment.perms.write {
            return Err(ERR_PERM);
        }
        let len = piece.len().min(segment.top - at);
        match aspace_write(aspace, at, &piece[..len]) {
            Owned::Yes => Ok((len, segment.top)),
            Owned::NotWritable => Err(ERR_BADADDR),
            Owned::NoMemory => Err(ERR_NOMEM),
        }
    };
    in_pieces(addr, bytes.len(), |at, range| {
        with_room(|| {
            with_table(|table| {
                let idx = stopped_slot(table, pid)?;
                write(table, idx, at, &bytes[range.clone()])
            })
        })
    })
}

/// The segments of the process `pid`, its own first, then what it has attached, and then the stacks of
/// those who joined its memory, each with how
/// many hold its memory: for text the spaces that have it and the execs that load it, for
/// shared memory the processes and the files, and 1 for what is the process's own.
pub fn segments(pid: Pid) -> crate::Result<Vec<(Segment, usize)>> {
    let mut list = Vec::new();
    list.try_reserve_exact(MAX_SEGMENTS + MAX_ATTACHED + MAX_STACKS).map_err(|_| ERR_NOMEM)?;
    let text = with_live(pid, |proc| {
        let Some(space) = &proc.space else { return Ok(None) };
        Ok(space.layout.with_leaf(|contents| {
            list.extend(contents.segments.iter().map(|&segment| (segment, 1)));
            list.extend(contents.attached.iter().map(attach::Attached::with_holders));
            list.extend(contents.stacks.iter().map(|&stack| (stack, 1)));
            contents.text.clone()
        }))
    })?;
    if let Some(text) = text {
        let holders = text.others();
        let is_text = |(segment, _): &&mut (Segment, usize)| segment.kind == Kind::Text;
        list.iter_mut().filter(is_text).for_each(|(_, count)| *count = holders);
    }
    Ok(list)
}

/// What a process has open, or nothing for one that is ending or a kernel process.
pub struct Files {
    /// The current directory.
    pub dir: Option<Arc<Chan>>,
    pub descriptors: Option<Arc<FdGroup>>,
}

/// What the process `pid` has open.
pub fn files(pid: Pid) -> crate::Result<Files> {
    with_live(pid, |proc| Ok(Files { dir: proc.cwd.clone(), descriptors: proc.fdg.clone() }))
}

/// The name space of a process and its current directory, or nothing for one that is ending or a kernel
/// process.
pub struct Surroundings {
    pub space: Option<Arc<Nspace>>,
    pub dir: Option<Arc<Chan>>,
}

/// The name space of the process `pid` and its current directory.
pub fn surroundings(pid: Pid) -> crate::Result<Surroundings> {
    with_live(pid, |proc| Ok(Surroundings { space: proc.ns.clone(), dir: proc.cwd.clone() }))
}

/// The file that the last exec of the process `pid`, or of the one it was forked from, opened
/// and loaded.  One that is kept after a fault has closed it.
pub fn text_file(pid: Pid) -> crate::Result<Arc<Chan>> {
    with_live(pid, |proc| proc.file.clone().ok_or(ERR_NO_TEXT))
}
