//! Shared memory in a process: what `segattach` and `segdetach` do.
//!
//! A process holds a reference to each [`Shared`] it maps, and lets go of it only
//! after the unmap: in [`detach`], when it ends, and in an exec.  The unmap goes a
//! stretch at a time, so an address space is freed only when nothing is attached.
//!
//! What it has attached is a list in the heap, with room for all of it from the first
//! attach on, so that the holds of the table lock that change it allocate nothing.

use super::text::Hold;
use super::*;
use crate::arch::{aspace_free, aspace_switch};
use crate::dev::{ERR_BADADDR, ERR_NOMEM};
use crate::segment::{self, BrkMove, Perms, Segment};
use crate::shared::Shared;

/// The most a process has attached at once: a window system has one for each window and
/// one for the screen.
pub const MAX_ATTACHED: usize = 40;

/// The error for an attach by a process that has [`MAX_ATTACHED`].
pub const ERR_ATTACHED: &str = "too many segments attached";

/// Shared memory that a process maps, and where.
#[derive(Clone)]
pub(super) struct Attached {
    segment: Segment,
    memory: Arc<Shared>,
}

impl Attached {
    /// Where it is mapped, and how many hold the memory.
    pub(super) fn with_holders(&self) -> (Segment, usize) {
        (self.segment, Arc::strong_count(&self.memory))
    }
}

/// All that is in the user memory of a process: its own segments and what it has
/// attached.
pub struct Layout<'a> {
    own: &'a Segments,
    attached: &'a [Attached],
}

impl<'a> Layout<'a> {
    pub(super) fn of(proc: &'a Proc) -> Layout<'a> {
        Layout { own: &proc.segments, attached: &proc.attached }
    }

    fn iter(&self) -> impl Iterator<Item = &'a Segment> + Clone {
        self.own.iter().chain(self.attached.iter().map(|held| &held.segment))
    }

    /// The segment that holds `addr`, or `None` when none does.
    pub fn find(&self, addr: usize) -> Option<&'a Segment> {
        self.iter().find(|seg| seg.contains(addr))
    }

    /// The segment that holds `addr`, or `None` when none does or it is the memory of a device.
    pub(super) fn readable(&self, addr: usize) -> Option<&'a Segment> {
        let holds = |held: &&Attached| held.segment.contains(addr) && !held.memory.is_device();
        let attached = || self.attached.iter().find(holds).map(|held| &held.segment);
        self.own.find(addr).or_else(attached)
    }

    /// The segment of the stack, or `None` for a process without one.
    pub fn stack(&self) -> Option<&'a Segment> {
        self.own.find_kind(Kind::Stack)
    }

    /// The [`segment::brk_move`] of the process, which is refused too when it would map
    /// pages where something is attached.
    pub fn brk_move(&self, new_top: usize) -> crate::Result<BrkMove> {
        let mv = segment::brk_move(self.own, new_top)?;
        let meets = |(base, top): (usize, usize)| {
            self.attached.iter().any(|held| held.segment.base < top && base < held.segment.top)
        };
        if mv.grow().is_some_and(meets) {
            return Err("brk_move: the end is in another segment");
        }
        Ok(mv)
    }
}

/// Run `f` with the running process, under the table's lock.
fn with_current<R>(f: impl FnOnce(&mut Proc) -> R) -> R {
    let me = up().expect("attach: no process runs");
    with_table(|table| {
        let idx = table.slot_of(me).expect("attach: process has no slot");
        f(&mut table.procs[idx])
    })
}

/// An empty list with room for all that a process can attach.
fn new_list() -> crate::Result<Vec<Attached>> {
    let mut list = Vec::new();
    list.try_reserve_exact(MAX_ATTACHED).map_err(|_| ERR_NOMEM)?;
    Ok(list)
}

/// Take what is attached at `base` off the list of the running process.
fn take(base: usize) -> Option<Attached> {
    with_current(|proc| {
        let at = proc.attached.iter().position(|held| held.segment.base == base)?;
        Some(proc.attached.swap_remove(at))
    })
}

/// Map `memory` in the running process, for it to write when `write` says so, and
/// return the address.  A failure changes nothing.
pub fn attach(memory: Arc<Shared>, write: bool) -> crate::Result<usize> {
    let aspace = current_aspace().ok_or(ERR_NOMEM)?;
    if with_current(|proc| proc.attached.capacity()) == 0 {
        let list = new_list()?;
        with_current(|proc| proc.attached = list);
    }
    let perms = Perms { write, exec: false };
    let held = Arc::clone(&memory);
    let base = with_current(|proc| {
        if proc.attached.len() == MAX_ATTACHED {
            return Err(ERR_ATTACHED);
        }
        let base = segment::room_for(Layout::of(proc).iter(), held.size()).ok_or(ERR_NOMEM)?;
        let segment = Segment::new(Kind::Shared, base, base + held.size(), perms);
        proc.attached.push(Attached { segment, memory: held });
        Ok(base)
    })?;
    if !memory.map(aspace, base, perms) {
        drop(take(base));
        return Err(ERR_NOMEM);
    }
    Ok(base)
}

/// Unmap the shared memory that holds the address `addr` from the running process, or
/// fail with [`ERR_BADADDR`] when none does.
pub fn detach(addr: usize) -> crate::Result<()> {
    let aspace = current_aspace().ok_or(ERR_BADADDR)?;
    let base = with_layout(|layout| {
        layout.find(addr).filter(|seg| seg.kind == Kind::Shared).map(|seg| seg.base)
    });
    let held = base.and_then(take).ok_or(ERR_BADADDR)?;
    held.memory.unmap(aspace, held.segment.base);
    Ok(())
}

/// Run `f` with the process `pid`, under the table's lock.
fn with_ending<R>(pid: Pid, f: impl FnOnce(&mut Proc) -> R) -> R {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("attach: an ending process has no slot");
        f(&mut table.procs[idx])
    })
}

/// Unmap all shared memory from the process `pid`, which is ending and so runs its program
/// no more, and let go of it.
pub(super) fn detach_all(pid: Pid) {
    let (attached, aspace) =
        with_ending(pid, |proc| (core::mem::take(&mut proc.attached), proc.aspace));
    if let Some(aspace) = aspace {
        unmap_all(attached, aspace);
    }
}

/// Unmap the text of its program from the process `pid`, which is ending, and let go of it.
pub(super) fn drop_text(pid: Pid) {
    let (text, aspace) = with_ending(pid, |proc| (proc.text.take(), proc.aspace));
    if let (Some(text), Some(aspace)) = (text, aspace) {
        text.unmap(aspace);
    }
}

/// Unmap all of `attached` from `aspace`, and let go of it.
fn unmap_all(attached: Vec<Attached>, aspace: AddrSpace) {
    for held in attached {
        held.memory.unmap(aspace, held.segment.base);
    }
}

/// What a process had before an exec: its address space, what is attached there, and its text.
#[must_use]
pub struct Replaced {
    aspace: AddrSpace,
    attached: Vec<Attached>,
    text: Option<Hold>,
    file: Option<Arc<Chan>>,
}

impl Replaced {
    pub(super) fn new(
        aspace: AddrSpace,
        attached: Vec<Attached>,
        text: Option<Hold>,
        file: Option<Arc<Chan>>,
    ) -> Replaced {
        Replaced { aspace, attached, text, file }
    }
}

/// Free the address space `old`, once what was attached there is unmapped, and then let go of
/// its text and close its file, which may sleep.
pub fn free_replaced(old: Replaced) {
    unmap_all(old.attached, old.aspace);
    aspace_free(old.aspace);
    drop((old.text, old.file));
}

/// Free `child`, the space of a fork that has failed, where [`share`] mapped `attached`.  The
/// caller lets go of its text after that.
pub(super) fn discard_child(attached: Vec<Attached>, child: AddrSpace) {
    unmap_all(attached, child);
    discard_aspace(child);
}

/// Map all that the running process has attached in `child`, the copy of its space `own`,
/// which is loaded again after, and return it for the child to hold.  On failure `child`
/// is freed.
pub(super) fn share(own: AddrSpace, child: AddrSpace) -> crate::Result<Vec<Attached>> {
    if with_current(|proc| proc.attached.is_empty()) {
        return Ok(Vec::new());
    }
    let Ok(mut attached) = new_list() else {
        discard_aspace(child);
        return Err(ERR_NOMEM);
    };
    with_current(|proc| attached.extend(proc.attached.iter().cloned()));
    let map = |held: &&Attached| held.memory.map(child, held.segment.base, held.segment.perms);
    let mapped = attached.iter().take_while(map).count();
    let is_mapped = mapped == attached.len();
    if !is_mapped {
        attached.truncate(mapped);
        unmap_all(core::mem::take(&mut attached), child);
        aspace_free(child);
    }
    aspace_switch(own);
    if is_mapped { Ok(attached) } else { Err(ERR_NOMEM) }
}
