//! The stacks of processes that share their memory.
//!
//! The first process of a program has the stack that the exec made.  Each that joins it has one of
//! its own, anywhere in the space, with a page below it that is never mapped, so that one that
//! overflows faults.  All members can read and write all stacks.  A process that ends, or execs,
//! unmaps its own, or leaves that to whoever is changing the space just then.  A copy of the space has copies of all of them, though only one process, and
//! that unmaps only the copy of its own.  The others stay, as something in the memory may point
//! there.

use super::attach::Layout;
use super::*;
use crate::arch::{aspace_map, aspace_unmap};
use crate::dev::{ERR_BADARG, ERR_NOMEM};
use crate::mem::PAGE_SIZE_4K;
use crate::segment::{self, Perms, Segment, THREAD_STACK_MIN, USTACK_SIZE};

/// The most stacks that a space has, beside the first.
pub const MAX_STACKS: usize = NPROC;

/// The error of a space that has all these.  It is no shortage that others could end.
pub const ERR_STACKS: &str = "too many stacks";

/// Map a stack of `len` bytes or a little more in `space`, all zeros, and return where it is.  A
/// failure changes nothing.
pub(super) fn map(space: &Space, len: usize) -> crate::Result<Segment> {
    if !(THREAD_STACK_MIN..=USTACK_SIZE).contains(&len) {
        return Err(ERR_BADARG);
    }
    let len = len.next_multiple_of(PAGE_SIZE_4K);
    space.change(|| {
        let stack = reserve(space, len)?;
        if !aspace_map(space.aspace(), stack.base, len, stack.perms) {
            aspace_unmap(space.aspace(), stack.base, len);
            forget(space, stack.base);
            return Err(ERR_NOMEM);
        }
        Ok(stack)
    })
}

/// Put a stack of `len` bytes, where there is room for it, on the list of `space`, which nobody
/// else changes.
fn reserve(space: &Space, len: usize) -> crate::Result<Segment> {
    if space.layout.with_leaf(|contents| contents.stacks.capacity()) == 0 {
        let mut list = Vec::new();
        list.try_reserve_exact(MAX_STACKS).map_err(|_| ERR_NOMEM)?;
        space.layout.with_leaf(|contents| contents.stacks = list);
    }
    space.layout.with_leaf(|contents| {
        if contents.stacks.len() == MAX_STACKS {
            return Err(ERR_STACKS);
        }
        let room = segment::room_for(Layout::of(contents).iter(), len + PAGE_SIZE_4K);
        let base = room.ok_or(ERR_NOMEM)? + PAGE_SIZE_4K;
        let stack = Segment::new(Kind::Thread, base, base + len, Perms::of(Kind::Thread));
        contents.stacks.push(stack);
        Ok(stack)
    })
}

/// Take the stack at `base`, which is not mapped, off the list of `space`.
fn forget(space: &Space, base: usize) {
    space.layout.with_leaf(|contents| contents.stacks.retain(|stack| stack.base != base));
}

/// Unmap the stack at `base` in `space`, for the process that had it, which runs no more there.  It
/// doesn't wait: while another changes the space, as in a long fork, that one unmaps it at the end.
pub(super) fn unmap(space: &Space, base: usize) {
    let is_marked = space.layout.with_leaf(|contents| {
        let stack = contents.stacks.iter_mut().find(|stack| stack.base == base);
        stack.map(|stack| stack.perms.write = false).is_some()
    });
    debug_assert!(is_marked, "a stack was not there");
    space.unmap_ended();
}

/// Whether `stack` is one whose process has ended, which is still to be unmapped.
fn has_ended(stack: &Segment) -> bool {
    !stack.perms.write
}

/// Whether there are any such in `space`.
pub(super) fn any_ended(space: &Space) -> bool {
    space.layout.with_leaf(|contents| contents.stacks.iter().any(has_ended))
}

/// Unmap all such in `space`, which nobody else changes.
pub(super) fn unmap_ended(space: &Space) {
    let next =
        || space.layout.with_leaf(|contents| contents.stacks.iter().copied().find(has_ended));
    while let Some(stack) = next() {
        let is_unmapped = aspace_unmap(space.aspace(), stack.base, stack.size());
        debug_assert!(is_unmapped, "a stack was not mapped");
        forget(space, stack.base);
    }
}

/// The list of the stacks of `own`, for a copy of it.
pub(super) fn copy_list(own: &Space) -> crate::Result<Vec<Segment>> {
    let mut list = Vec::new();
    if own.layout.with_leaf(|contents| contents.stacks.is_empty()) {
        return Ok(list);
    }
    list.try_reserve_exact(MAX_STACKS).map_err(|_| ERR_NOMEM)?;
    own.layout.with_leaf(|contents| list.extend_from_slice(&contents.stacks));
    Ok(list)
}
