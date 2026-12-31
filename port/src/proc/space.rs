//! The user memory of a process: its address space, and what is mapped there.
//!
//! A [`Space`] is held by reference.  Each process that has it is a member until it leaves, by an
//! exec or as it ends.  The last member to leave unmaps what is attached and the text, as a
//! process, since letting go of that may wait.  One that is [kept](broken) after a fault is no
//! member, but the text stays for it, and goes with the last reference.  Its reference goes later, when no CPU has the
//! address space loaded for it any more, and whoever drops the last one [frees](release) the
//! address space.
//!
//! Members are looked up in the process table and not counted.  A process joins and leaves in one
//! hold of the table lock, so what [`Table::is_alone`] says is true until that hold ends.
//!
//! Two locks guard a space:
//!
//! - `changing` is held by whoever maps or unmaps something, or copies the space, from the look at
//!   the layout until all is done.  It may sleep, and is taken before the table lock.
//!   Who ends doesn't wait for it.
//! - `layout` guards the lists of what is where, and is held for a look or one change of them.  It
//!   may be taken under the table lock, and nothing is taken under it.

use super::attach::Attached;
use super::text::Hold;
use super::*;
use crate::arch::{aspace_free, aspace_kernel, aspace_switch, splhi, splx};
use crate::dev::ERR_NOMEM;
use crate::qlock::QLock;
use crate::segment::Segment;
use core::sync::atomic::AtomicU64;

/// The number of a space, which no other ever has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpaceId(u64);

static NEXT_NUMBER: AtomicU64 = AtomicU64::new(1);

/// What a process may still do with its space.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Membership {
    /// Run there.
    Full,
    /// Nothing: it has faulted, and a debugger may look at its memory and its text.
    Kept,
    /// Nothing: it is ending.
    Left,
}

/// What is mapped in a space.
pub(super) struct Contents {
    /// The segments of the program.
    pub(super) segments: Segments,
    /// The shared memory.
    pub(super) attached: Vec<Attached>,
    /// The [stacks](stacks) of those who joined.
    pub(super) stacks: Vec<Segment>,
    /// The hold on the text, for a program that was loaded.
    pub(super) text: Option<Hold>,
}

/// The user memory of a process.
pub struct Space {
    number: SpaceId,
    aspace: AddrSpace,
    /// Whether `aspace` is still to be freed.
    has_memory: bool,
    pub(super) changing: QLock<()>,
    pub(super) layout: IrqLock<Contents>,
}

impl Space {
    /// The space of a program that is in `aspace`, with its `segments` and the text that is
    /// mapped there.  When there is no memory for it `aspace` is [discarded](discard_aspace).
    pub fn new(
        aspace: AddrSpace,
        segments: Segments,
        text: Option<Hold>,
    ) -> crate::Result<Arc<Space>> {
        let contents = Contents { segments, attached: Vec::new(), stacks: Vec::new(), text: None };
        let space = Space {
            number: SpaceId(NEXT_NUMBER.fetch_add(1, Ordering::Relaxed)),
            aspace,
            has_memory: false,
            changing: QLock::new(()),
            layout: IrqLock::new("layout", contents),
        };
        let Ok(mut space) = Arc::try_new(space) else {
            discard_aspace(aspace);
            return Err(ERR_NOMEM);
        };
        Arc::get_mut(&mut space).expect("space: it is new").has_memory = true;
        space.layout.with_leaf(|contents| contents.text = text);
        Ok(space)
    }

    pub fn number(&self) -> SpaceId {
        self.number
    }

    pub fn aspace(&self) -> AddrSpace {
        self.aspace
    }

    /// Run `f` with the layout.  `f` takes no lock.
    pub fn with_layout<R>(&self, f: impl FnOnce(Layout) -> R) -> R {
        self.layout.with_leaf(|contents| f(Layout::of(contents)))
    }

    /// Run `f`, which may sleep, while nobody else maps or unmaps anything here.
    pub fn change<R>(&self, f: impl FnOnce() -> R) -> R {
        let result = self.changing.with(|()| {
            stacks::unmap_ended(self);
            f()
        });
        self.unmap_ended();
        result
    }

    /// Unmap the stacks of those who have ended, or leave it to whoever changes something here now,
    /// and calls this after that.
    pub(super) fn unmap_ended(&self) {
        while stacks::any_ended(self)
            && self.changing.try_with(|()| stacks::unmap_ended(self)).is_some()
        {}
    }

    /// Set the end of the data segment, once the pages up to there are mapped, or those from there
    /// on are not.
    pub fn set_bss_top(&self, top: usize) {
        self.layout.with_leaf(|contents| {
            if let Some(bss) = contents.segments.find_kind_mut(Kind::Bss) {
                bss.top = top;
            }
        });
    }

    /// Unmap all shared memory, and let go of it.
    pub(super) fn detach_all(&self) {
        let attached = self.layout.with_leaf(|contents| core::mem::take(&mut contents.attached));
        for held in attached {
            held.unmap(self.aspace);
        }
    }

    /// Unmap the text, and let go of it.
    pub(super) fn drop_text(&self) {
        if let Some(text) = self.layout.with_leaf(|contents| contents.text.take()) {
            text.unmap(self.aspace);
        }
    }
}

impl Drop for Space {
    fn drop(&mut self) {
        debug_assert!(!self.has_memory, "a space is dropped and not released");
    }
}

/// Let go of `space`, which this CPU has not loaded as a member.  The last to do so frees the
/// address space, where nothing is attached any more, and then lets go of the text.  No lock is
/// held, as this takes long for a large space.  No user space is loaded after a free.
pub(super) fn release(space: Arc<Space>) {
    let Some(mut space) = Arc::into_inner(space) else {
        return;
    };
    let text = space.layout.with_leaf(|contents| {
        debug_assert!(contents.attached.is_empty());
        contents.text.take()
    });
    aspace_free(space.aspace);
    space.has_memory = false;
    drop(text);
}

/// [`release`] a space that no process has had, and load that of the running process again.
pub fn discard(space: Arc<Space>) {
    space.detach_all();
    release(space);
    load_own();
}

/// Free `aspace`, a space built for a call that has failed, and load the
/// running process's own space again.  The free leaves the machine with no
/// user space loaded, and the failed call goes back to user mode without
/// passing through the scheduler, which would load it.  A kernel process has
/// no space to load, so for one this only frees.
pub fn discard_aspace(aspace: AddrSpace) {
    aspace_free(aspace);
    load_own();
}

/// Load the running process's own space, for a copy from it or the way back to it.  A kernel
/// process has none, so for one this does nothing.
pub(super) fn load_own() {
    if let Some(own) = current_aspace() {
        aspace_switch(own);
    }
}

/// The space of the running process, or `None` for a kernel process.  Panics when no process
/// runs.
pub fn current_space() -> Option<Arc<Space>> {
    let me = up().expect("current_space: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_space: process has no slot");
        table.procs[idx].space.clone()
    })
}

/// The number of the space that the live process `pid` has now, or `None` for a kernel process.
pub fn space_of(pid: Pid) -> crate::Result<Option<SpaceId>> {
    info::with_live(pid, |proc| Ok(proc.space.as_deref().map(Space::number)))
}

impl Table {
    /// Whether a CPU has a member of `space`.  None gets one while this hold lasts.
    pub(super) fn is_running(&self, space: &Arc<Space>) -> bool {
        self.procs.iter().any(|proc| {
            proc.cpu.is_some() && proc.space.as_ref().is_some_and(|its| Arc::ptr_eq(its, space))
        })
    }

    /// Whether no other process may run in the space of the one in the slot `idx`.
    pub(super) fn is_alone(&self, idx: usize) -> bool {
        !(0..NPROC).any(|other| other != idx && self.is_member_beside(other, idx, Membership::Full))
    }

    /// Whether the process in the slot `other` is as `membership` says in the space of the one in
    /// the slot `idx`.
    pub(super) fn is_member_beside(
        &self,
        other: usize,
        idx: usize,
        membership: Membership,
    ) -> bool {
        let (its, own) = (&self.procs[other], &self.procs[idx].space);
        let is_same = its.space.as_ref().zip(own.as_ref()).is_some_and(|(a, b)| Arc::ptr_eq(a, b));
        is_same && its.membership == membership
    }
}

/// Have the process `pid`, which is ending, leave its space.  The last that may run there unmaps
/// the shared memory, and the text too unless one that is kept has it.
pub(super) fn leave(pid: Pid) {
    if let Some((space, is_kept)) = step_back(pid, Membership::Left) {
        space.detach_all();
        if !is_kept {
            space.drop_text();
        }
    }
}

/// Have the process `pid`, which has faulted, [keep](Membership::Kept) only the memory and the text
/// of its space.  The last that may run there unmaps the shared memory.
pub(super) fn keep_memory(pid: Pid) {
    if let Some((space, _)) = step_back(pid, Membership::Kept) {
        space.detach_all();
    }
}

/// Have the process `pid` be only `membership` of its space from now on.  When no other may run
/// there this returns the space, and whether another keeps it.
fn step_back(pid: Pid, membership: Membership) -> Option<(Arc<Space>, bool)> {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("space: process has no slot");
        if membership == Membership::Left {
            stop::leave_others(table, idx);
        }
        table.procs[idx].membership = membership;
        let space = table.is_alone(idx).then(|| table.procs[idx].space.clone())??;
        let is_kept = |other| table.is_member_beside(other, idx, Membership::Kept);
        Some((space, (0..NPROC).any(|other| other != idx && is_kept(other))))
    })
}

/// What a process had before an exec: its space, and the file of its program.
#[must_use]
pub struct Replaced {
    pub(super) space: Arc<Space>,
    /// Whether it was the last member.
    pub(super) was_alone: bool,
    /// Its own [stack](stacks), if it had joined.
    pub(super) stack: Option<usize>,
    pub(super) file: Option<Arc<Chan>>,
}

/// Let go of `old`, which may sleep.  No user space is loaded after this.
pub fn free_replaced(old: Replaced) {
    if old.was_alone {
        old.space.detach_all();
    } else if let Some(stack) = old.stack {
        stacks::unmap(&old.space, stack);
    }
    let status = splhi();
    aspace_kernel();
    splx(status);
    release(old.space);
    drop(old.file);
}

/// Let go of `space`, whose address space the test frees.
#[cfg(test)]
pub(super) fn forget_for_test(space: Arc<Space>) {
    if let Some(mut space) = Arc::into_inner(space) {
        space.has_memory = false;
    }
}
