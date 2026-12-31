//! Shared memory in a process: what `segattach` and `segdetach` do.
//!
//! Its [`Space`] holds a reference to each [`Shared`] that is mapped there, and lets go of it only
//! after the unmap: in [`detach`], and when its last member ends or execs.  The unmap goes a
//! stretch at a time, so an address space is freed only when nothing is attached.
//!
//! What is attached is a list in the heap, with room for all of it from the first
//! attach on, so that the holds of a lock that change it allocate nothing.

use super::space::Contents;
use super::*;
use crate::dev::{ERR_BADADDR, ERR_NOMEM};
use crate::segment::{self, BrkMove, Perms, Segment};
use crate::shared::{Shared, SharedId};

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

    /// Unmap it from `aspace`, where it is.
    pub(super) fn unmap(&self, aspace: AddrSpace) {
        self.memory.unmap(aspace, self.segment.base);
    }
}

/// All that is in a [`Space`]: the segments of the program, what is attached, and the
/// [stacks](super::stacks) of those who joined.
pub struct Layout<'a> {
    own: &'a Segments,
    attached: &'a [Attached],
    stacks: &'a [Segment],
}

impl<'a> Layout<'a> {
    pub(super) fn of(contents: &'a Contents) -> Layout<'a> {
        Layout { own: &contents.segments, attached: &contents.attached, stacks: &contents.stacks }
    }

    /// That of a process with no user memory.
    pub(super) fn empty() -> Layout<'static> {
        static NONE: Segments = Segments::new();
        Layout { own: &NONE, attached: &[], stacks: &[] }
    }

    /// The segments of the program.
    #[cfg(test)]
    pub(super) fn own(&self) -> &'a Segments {
        self.own
    }

    /// How many bytes it has, but for what is attached.
    pub(super) fn own_size(&self) -> usize {
        self.own.iter().chain(self.stacks).map(Segment::size).sum()
    }

    /// All segments.
    pub(super) fn iter(&self) -> impl Iterator<Item = &'a Segment> + Clone + use<'a> {
        let attached = self.attached.iter().map(|held| &held.segment);
        self.own.iter().chain(attached).chain(self.stacks)
    }

    /// The segment that holds `addr`, or `None` when none does.
    pub fn find(&self, addr: usize) -> Option<&'a Segment> {
        self.iter().find(|seg| seg.contains(addr))
    }

    /// The segment that holds `addr`, or `None` when none does or it is the memory of a device.
    pub(super) fn readable(&self, addr: usize) -> Option<&'a Segment> {
        let holds = |held: &&Attached| held.segment.contains(addr) && !held.memory.is_device();
        let attached = || self.attached.iter().find(holds).map(|held| &held.segment);
        let stacks = || self.stacks.iter().find(|stack| stack.contains(addr));
        self.own.find(addr).or_else(attached).or_else(stacks)
    }

    /// The shared memory that holds `addr` and where that is in it, or `None` in it when the memory
    /// is of this space alone.  Fails when nothing holds a word there, or the memory is a device's.
    pub(super) fn memory_at(&self, addr: usize) -> crate::Result<Option<(SharedId, usize)>> {
        let segment = self.find(addr).filter(|seg| seg.top - addr >= size_of::<u32>());
        let base = segment.ok_or(ERR_BADADDR)?.base;
        let Some(held) = self.attached.iter().find(|held| held.segment.contains(addr)) else {
            return Ok(None);
        };
        if held.memory.is_device() {
            return Err(ERR_BADADDR);
        }
        Ok(Some((held.memory.number(), addr - base)))
    }

    /// The stack that holds `addr`, whoever's it is, or `None` when none does.
    pub fn stack_at(&self, addr: usize) -> Option<&'a Segment> {
        self.find(addr).filter(|seg| matches!(seg.kind, Kind::Stack | Kind::Thread))
    }

    /// The [`segment::brk_move`] of the process, which is refused too when it would map
    /// pages where something is attached or a stack is.
    pub fn brk_move(&self, new_top: usize) -> crate::Result<BrkMove> {
        let mv = segment::brk_move(self.own, new_top)?;
        let meets = |(base, top): (usize, usize)| {
            let others = self.attached.iter().map(|held| &held.segment).chain(self.stacks);
            others.into_iter().any(|seg| seg.lowest() < top && base < seg.top)
        };
        if mv.grow().is_some_and(meets) {
            return Err("brk_move: the end is in another segment");
        }
        Ok(mv)
    }
}

/// An empty list with room for all that a process can attach.
fn new_list() -> crate::Result<Vec<Attached>> {
    let mut list = Vec::new();
    list.try_reserve_exact(MAX_ATTACHED).map_err(|_| ERR_NOMEM)?;
    Ok(list)
}

/// Take what is attached at `base` off the list of `space`.
fn take(space: &Space, base: usize) -> Option<Attached> {
    space.layout.with_leaf(|contents| {
        let at = contents.attached.iter().position(|held| held.segment.base == base)?;
        Some(contents.attached.swap_remove(at))
    })
}

/// Map `memory` in the running process, for it to write when `write` says so, and
/// return the address.  A failure changes nothing.
pub fn attach(memory: Arc<Shared>, write: bool) -> crate::Result<usize> {
    let space = current_space().ok_or(ERR_NOMEM)?;
    space.change(|| attach_in(&space, memory, write))
}

/// [`attach`] in `space`, which nobody else changes.
fn attach_in(space: &Space, memory: Arc<Shared>, write: bool) -> crate::Result<usize> {
    if space.layout.with_leaf(|contents| contents.attached.capacity()) == 0 {
        let list = new_list()?;
        space.layout.with_leaf(|contents| contents.attached = list);
    }
    let perms = Perms { write, exec: false };
    let held = Arc::clone(&memory);
    let base = space.layout.with_leaf(|contents| {
        if contents.attached.len() == MAX_ATTACHED {
            return Err(ERR_ATTACHED);
        }
        let room = segment::room_for(Layout::of(contents).iter(), held.size());
        let base = room.ok_or(ERR_NOMEM)?;
        let segment = Segment::new(Kind::Shared, base, base + held.size(), perms);
        contents.attached.push(Attached { segment, memory: held });
        Ok(base)
    })?;
    if !memory.map(space.aspace(), base, perms) {
        drop(take(space, base));
        return Err(ERR_NOMEM);
    }
    Ok(base)
}

/// Unmap the shared memory that holds the address `addr` from the running process, or
/// fail with [`ERR_BADADDR`] when none does.
pub fn detach(addr: usize) -> crate::Result<()> {
    let space = current_space().ok_or(ERR_BADADDR)?;
    let held = space.change(|| {
        let base = space.with_layout(|layout| {
            layout.find(addr).filter(|seg| seg.kind == Kind::Shared).map(|seg| seg.base)
        });
        let held = base.and_then(|base| take(&space, base))?;
        held.unmap(space.aspace());
        Some(held)
    });
    held.map(drop).ok_or(ERR_BADADDR)
}

/// Map all that is attached in `own` in `child` too, the copy of it, which holds it then.  A
/// failure leaves some of it there.
pub(super) fn share(own: &Space, child: &Space) -> crate::Result<()> {
    if own.with_layout(|layout| layout.attached.is_empty()) {
        return Ok(());
    }
    let mut attached = new_list()?;
    own.with_layout(|layout| attached.extend(layout.attached.iter().cloned()));
    let map =
        |held: &&Attached| held.memory.map(child.aspace(), held.segment.base, held.segment.perms);
    let mapped = attached.iter().take_while(map).count();
    let is_mapped = mapped == attached.len();
    attached.truncate(mapped);
    child.layout.with_leaf(|contents| contents.attached = attached);
    if is_mapped { Ok(()) } else { Err(ERR_NOMEM) }
}
