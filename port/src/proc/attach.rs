//! Shared memory in a process: what `segattach` and `segdetach` do.
//!
//! A process holds a reference to each [`Shared`] it maps, and lets go of it only
//! after the unmap: in [`detach`], when it ends, and in an exec.  The unmap goes a
//! stretch at a time, so an address space is freed only when nothing is attached.

use super::*;
use crate::arch::{aspace_free, aspace_switch};
use crate::dev::{ERR_BADADDR, ERR_NOMEM};
use crate::segment::{MAX_ATTACHED, Perms, Segment};
use crate::shared::Shared;

/// The error for an attach by a process that has [`MAX_ATTACHED`].
pub const ERR_ATTACHED: &str = "too many segments attached";

/// Shared memory that a process maps.
#[derive(Clone)]
pub(super) struct Attached {
    base: usize,
    perms: Perms,
    memory: Arc<Shared>,
}

/// What a process has attached, in no order.
pub(super) type AttachedSet = [Option<Attached>; MAX_ATTACHED];

/// A process that has nothing attached.
pub(super) const NONE_ATTACHED: AttachedSet = [const { None }; MAX_ATTACHED];

/// Run `f` with the running process, under the table's lock.
fn with_current<R>(f: impl FnOnce(&mut Proc) -> R) -> R {
    let me = up().expect("attach: no process runs");
    with_table(|table| {
        let idx = table.slot_of(me).expect("attach: process has no slot");
        f(&mut table.procs[idx])
    })
}

/// Map `memory` in the running process, for it to write when `write` says so, and
/// return the address.  A failure changes nothing.
pub fn attach(memory: Arc<Shared>, write: bool) -> crate::Result<usize> {
    let aspace = current_aspace().ok_or(ERR_NOMEM)?;
    let slot = with_current(|proc| proc.attached.iter().position(|held| held.is_none()));
    let slot = slot.ok_or(ERR_ATTACHED)?;
    let mut segments = current_segments();
    let base = segments.room_for(memory.size()).ok_or(ERR_NOMEM)?;
    let perms = Perms { write, exec: false };
    segments.push(Segment::new(Kind::Shared, base, base + memory.size(), perms))?;
    if !memory.map(aspace, base, perms) {
        return Err(ERR_NOMEM);
    }
    with_current(|proc| {
        proc.segments = segments;
        proc.attached[slot] = Some(Attached { base, perms, memory });
    });
    Ok(base)
}

/// Unmap the shared memory that holds the address `addr` from the running process, or
/// fail with [`ERR_BADADDR`] when none does.
pub fn detach(addr: usize) -> crate::Result<()> {
    let aspace = current_aspace().ok_or(ERR_BADADDR)?;
    let detached = with_current(|proc| {
        let base = proc.segments.find(addr).filter(|seg| seg.kind == Kind::Shared)?.base;
        proc.segments.remove(base);
        proc.attached.iter_mut().find_map(|held| held.take_if(|held| held.base == base))
    });
    let detached = detached.ok_or(ERR_BADADDR)?;
    detached.memory.unmap(aspace, detached.base);
    Ok(())
}

/// Unmap all shared memory from the process `pid`, which is ending.
pub(super) fn detach_all(pid: Pid) {
    let (attached, aspace) = with_table(|table| {
        let idx = table.slot_of(pid).expect("detach_all: process has no slot");
        let proc = &mut table.procs[idx];
        (core::mem::replace(&mut proc.attached, NONE_ATTACHED), proc.aspace)
    });
    if let Some(aspace) = aspace {
        unmap_all(attached, aspace);
    }
}

/// Unmap all of `attached` from `aspace`, and let go of it.
fn unmap_all(attached: AttachedSet, aspace: AddrSpace) {
    for held in attached.into_iter().flatten() {
        held.memory.unmap(aspace, held.base);
    }
}

/// Free `old`, the address space the running process had before an exec, once what was
/// attached there is unmapped.
pub fn free_replaced(old: AddrSpace) {
    unmap_all(with_current(|proc| core::mem::replace(&mut proc.attached, NONE_ATTACHED)), old);
    aspace_free(old);
}

/// Free `child`, the space of a fork that has failed, where [`share`] mapped `attached`.
pub(super) fn discard_child(attached: AttachedSet, child: AddrSpace) {
    unmap_all(attached, child);
    discard_aspace(child);
}

/// What the running process has attached, for a child to share.
pub(super) fn current_attached() -> AttachedSet {
    with_current(|proc| proc.attached.clone())
}

/// Map all of `attached` in `child`, the copy of the running process's space `own`,
/// which is loaded again after.  On failure `child` is freed.
pub(super) fn share(attached: &AttachedSet, own: AddrSpace, child: AddrSpace) -> crate::Result<()> {
    if attached.iter().all(|held| held.is_none()) {
        return Ok(());
    }
    let map = |held: &&Attached| held.memory.map(child, held.base, held.perms);
    let mapped = attached.iter().flatten().take_while(map).count();
    let is_mapped = mapped == attached.iter().flatten().count();
    if !is_mapped {
        for held in attached.iter().flatten().take(mapped) {
            held.memory.unmap(child, held.base);
        }
        aspace_free(child);
    }
    aspace_switch(own);
    if is_mapped { Ok(()) } else { Err(ERR_NOMEM) }
}
