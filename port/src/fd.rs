//! The file-descriptor group: the table of open Chans a process's
//! descriptors name, shared between processes by reference count.  A
//! descriptor is an index into the group's fixed table of [`NFD`]
//! slots; a new Chan takes the lowest free slot, and a close frees its
//! slot.  The group is shared as an `Arc<FdGroup>`: a fork without the
//! copy flag shares the group itself, and a fork with it copies the
//! table's descriptors into a group of its own.
//!
//! Whether an exec closes a descriptor is kept in its slot and not in the
//! Chan, which other descriptors may name too.

use alloc::sync::Arc;

use crate::chan::Chan;
use crate::dev::{ERR_BADFD, ERR_NOMEM};
use crate::mcslock::IrqLock;

/// The number of descriptors in a group.
pub const NFD: usize = 64;

/// A descriptor in use: the open file it names, and whether an exec closes it.
#[derive(Clone)]
struct Descriptor {
    chan: Arc<Chan>,
    close_on_exec: bool,
}

impl Descriptor {
    /// A descriptor for `chan`, with a reference of its own, that an exec
    /// leaves open.
    fn new(chan: &Arc<Chan>) -> Descriptor {
        Descriptor { chan: Arc::clone(chan), close_on_exec: false }
    }
}

/// The open files of a group: the fixed table of slots, each holding a
/// descriptor or nothing, behind a lock so a group shared between processes
/// keeps one table.  When the last process lets go of the group its files drop
/// where they are, one after another, and since nobody else has the group no lock
/// is held, so a device's close may sleep.
pub struct FdGroup {
    fds: IrqLock<[Option<Descriptor>; NFD]>,
}

impl FdGroup {
    /// An empty group.
    pub const fn new() -> FdGroup {
        FdGroup { fds: IrqLock::new("fd", [const { None }; NFD]) }
    }

    /// A group whose slots 0, 1 and 2 hold `a`, `b` and `c`, the rest
    /// empty.
    pub fn with_std(a: Arc<Chan>, b: Arc<Chan>, c: Arc<Chan>) -> FdGroup {
        let group = FdGroup::new();
        group.fds.with(|fds| {
            fds[0] = Some(Descriptor::new(&a));
            fds[1] = Some(Descriptor::new(&b));
            fds[2] = Some(Descriptor::new(&c));
        });
        group
    }

    /// An empty group to share, or an error when there is no memory.  It is
    /// made in the heap, since it is large for a stack.
    #[inline(never)]
    pub fn shared() -> crate::Result<Arc<FdGroup>> {
        let mut new = Arc::try_new_uninit().map_err(|_| ERR_NOMEM)?;
        Arc::get_mut(&mut new).expect("no other has it").write(FdGroup::new());
        // SAFETY: the whole group has just been written.
        Ok(unsafe { new.assume_init() })
    }

    /// A copy of `from`: the same Chans in the same slots, closed by an exec
    /// or not as they were, in a group of its own, or an error when there is
    /// no memory.  The copy takes both groups' locks nested, with
    /// interrupts masked, across the [`NFD`] clones: bounded latency and
    /// no lock cycle.  No Chan drops here, the slots of the new group all
    /// starting empty.
    pub fn copy(from: &FdGroup) -> crate::Result<Arc<FdGroup>> {
        let group = FdGroup::shared()?;
        from.fds.with(|src| {
            group.fds.with(|dst| {
                for (slot, descriptor) in dst.iter_mut().zip(src.iter()) {
                    *slot = descriptor.clone();
                }
            })
        });
        Ok(group)
    }

    /// The Chan the descriptor `fd` names, or an error when it names no
    /// open file.
    pub fn get(&self, fd: u64) -> crate::Result<Arc<Chan>> {
        let fd = fd as usize;
        if fd >= NFD {
            return Err(ERR_BADFD);
        }
        self.fds.with(|fds| fds[fd].as_ref().map(|fd| Arc::clone(&fd.chan)).ok_or(ERR_BADFD))
    }

    /// The Chan of each descriptor, all in one hold of the lock.  The caller drops them with no
    /// lock held.
    pub fn chans(&self) -> [Option<Arc<Chan>>; NFD] {
        self.fds.with(|fds| fds.each_ref().map(|slot| slot.as_ref().map(|fd| Arc::clone(&fd.chan))))
    }

    /// Which descriptors name an open file, all in one hold of the lock.
    pub fn in_use(&self) -> [bool; NFD] {
        self.fds.with(|fds| fds.each_ref().map(Option::is_some))
    }

    /// Put `chan` in the lowest free descriptor slot, to be closed by an exec
    /// or not as `close_on_exec` says, returning the slot, or an error when
    /// the group is full: the group takes its own reference and the caller
    /// keeps its own, so a full group turns the open away with the Chan's last
    /// reference still in the caller's hands, to drop outside the lock.
    pub fn alloc(&self, chan: &Arc<Chan>, close_on_exec: bool) -> crate::Result<usize> {
        self.fds.with(|fds| {
            let Some(fd) = fds.iter().position(|slot| slot.is_none()) else {
                return Err(ERR_BADFD);
            };
            fds[fd] = Some(Descriptor { close_on_exec, ..Descriptor::new(chan) });
            Ok(fd)
        })
    }

    /// Put `a` and `b` in the two lowest free slots in one hold of the lock,
    /// returning the slots, or an error, with the group as it was, when it
    /// has no two free.  The references are taken as [`FdGroup::alloc`]
    /// takes them.
    pub fn alloc_pair(&self, a: &Arc<Chan>, b: &Arc<Chan>) -> crate::Result<(usize, usize)> {
        self.fds.with(|fds| {
            let mut free = (0..NFD).filter(|&fd| fds[fd].is_none());
            let (Some(first), Some(second)) = (free.next(), free.next()) else {
                return Err(ERR_BADFD);
            };
            fds[first] = Some(Descriptor::new(a));
            fds[second] = Some(Descriptor::new(b));
            Ok((first, second))
        })
    }

    /// Free the descriptor `fd`, or return an error when it names no
    /// open file.  The Chan leaves the slot under the lock and drops
    /// after releasing it: when this was the group's last reference the
    /// drop runs the device's close, which may sleep, and no lock is
    /// held by then.
    pub fn close(&self, fd: u64) -> crate::Result<()> {
        let fd = fd as usize;
        if fd >= NFD {
            return Err(ERR_BADFD);
        }
        let chan = self.fds.with(|fds| fds[fd].take());
        if chan.is_some() { Ok(()) } else { Err(ERR_BADFD) }
    }

    /// Close every descriptor opened to be closed by an exec, which the new
    /// program does not inherit, and no other that names the same Chan.  The
    /// Chans leave their slots under the lock, all in one hold, and drop after
    /// releasing it, as [`FdGroup::close`] does, so a device's close, which may
    /// sleep, runs with no lock held.
    pub fn close_on_exec(&self) {
        let mut taken = [const { None::<Arc<Chan>> }; NFD];
        self.fds.with(|fds| {
            for (slot, chan) in fds.iter_mut().zip(&mut taken) {
                *chan = slot.take_if(|fd| fd.close_on_exec).map(|fd| fd.chan);
            }
        });
    }

    /// Put the Chan the descriptor `oldfd` names into the descriptor
    /// `newfd`, returning the slot: a `newfd` of -1 — `u64::MAX` — takes
    /// the lowest free slot, and a `newfd` naming an open descriptor
    /// replaces it, the Chan that was there leaving the slot under the
    /// lock and dropping after releasing it, as [`FdGroup::close`] does,
    /// so a device's close, which may sleep, runs with no lock held.  An exec
    /// leaves the new descriptor open, whatever it does with `oldfd`.  The
    /// group takes its own reference to the Chan, and the errors are the
    /// bad file descriptor of `oldfd` or `newfd` and, for -1, a full
    /// group.
    pub fn dup(&self, oldfd: u64, newfd: u64) -> crate::Result<usize> {
        let chan = self.get(oldfd)?;
        let (slot, replaced) = self.fds.with(|fds| {
            let slot = if newfd == u64::MAX {
                fds.iter().position(|slot| slot.is_none()).ok_or(ERR_BADFD)?
            } else {
                let slot = newfd as usize;
                if slot >= NFD {
                    return Err(ERR_BADFD);
                }
                slot
            };
            Ok((slot, fds[slot].replace(Descriptor::new(&chan))))
        })?;
        drop(replaced);
        Ok(slot)
    }
}

impl Default for FdGroup {
    fn default() -> FdGroup {
        FdGroup::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chan::Chan;
    use crate::dev::CONSOLE;
    use alloc::vec::Vec;

    /// A Chan of the console device for the file `path`.
    fn chan(path: u64) -> Arc<Chan> {
        Chan::new(CONSOLE, crate::chan::Qid { path, version: 0, ty: 0 }, b"cons")
            .expect("there is memory")
    }

    /// An open Chan of the counting device for the file `path`.
    fn counting_chan(path: u64) -> Arc<Chan> {
        let qid = crate::chan::Qid { path, version: 0, ty: 0 };
        Chan::new_open(crate::dev::COUNTING, qid, b"counted", 0).expect("there is memory")
    }

    /// An open takes the lowest free slot, a close frees its slot for the
    /// next open to take, and a descriptor past the table names no file.
    #[test]
    fn open_takes_the_lowest_free_slot() {
        let group = FdGroup::new();
        let a = chan(1);
        let b = chan(2);
        let c = chan(3);
        assert_eq!(group.alloc(&a, false), Ok(0));
        assert_eq!(group.alloc(&b, false), Ok(1));
        assert!(Arc::ptr_eq(&group.get(0).expect("slot 0"), &a));
        assert!(Arc::ptr_eq(&group.get(1).expect("slot 1"), &b));
        assert!(group.get(2).is_err());
        assert!(group.get(NFD as u64).is_err());

        assert_eq!(group.close(0), Ok(()));
        assert!(group.close(0).is_err());
        assert_eq!(group.alloc(&c, false), Ok(0));

        let full = FdGroup::new();
        for path in 0..NFD as u64 {
            assert_eq!(full.alloc(&chan(path), false), Ok(path as usize));
        }
        assert!(full.alloc(&chan(99), false).is_err());
    }

    /// A copy holds the same Chans in the same slots, so the two groups
    /// share the files but not the table: closing a descriptor in one
    /// leaves the other's slot standing.
    #[test]
    fn copy_shares_the_chans_not_the_table() {
        let group = FdGroup::with_std(chan(1), chan(2), chan(3));
        let copy = FdGroup::copy(&group).expect("there is memory");

        for fd in 0..3u64 {
            assert!(Arc::ptr_eq(
                &copy.get(fd).expect("the slot"),
                &group.get(fd).expect("the slot")
            ));
        }
        assert!(copy.get(3).is_err());

        assert_eq!(copy.close(1), Ok(()));
        assert!(group.get(1).is_ok());
        assert!(copy.get(1).is_err());

        assert_eq!(group.alloc(&chan(4), false), Ok(3));
        assert!(copy.get(1).is_err());
    }

    /// A dup with -1 takes the lowest free slot and holds the same Chan,
    /// a dup onto a free slot takes it, and a dup onto an open
    /// descriptor replaces it: the Chan that was there is then the
    /// group's only reference — counted here, with the process-table
    /// lock keeping the other close-counting tests apart — so its
    /// device's close runs.  A bad descriptor names no slot.
    #[test]
    fn dup_takes_a_slot_and_replaces_what_was_there() {
        let _lock = crate::proc::lock_for_test();
        let group = FdGroup::new();
        let cons = chan(1);
        assert_eq!(group.alloc(&cons, false), Ok(0));
        assert_eq!(group.alloc(&chan(2), false), Ok(1));

        assert_eq!(group.dup(0, u64::MAX), Ok(2));
        assert!(Arc::ptr_eq(&group.get(2).expect("the new slot"), &cons));
        assert!(Arc::ptr_eq(&group.get(0).expect("the old slot"), &cons));

        let before = crate::chan::tests::closes();
        let counted = counting_chan(7);
        assert_eq!(group.alloc(&counted, false), Ok(3));
        drop(counted);
        assert_eq!(group.dup(0, 3), Ok(3));
        assert!(Arc::ptr_eq(&group.get(3).expect("the duped slot"), &cons));
        assert_eq!(crate::chan::tests::closes(), before + 1);

        assert!(group.dup(9, u64::MAX).is_err());
        assert!(group.dup(0, NFD as u64).is_err());
    }

    /// An open keeps its mode in the Chan, and a failed one keeps nothing.
    #[test]
    fn an_open_keeps_its_mode() {
        use crate::syscall::{OEXEC, OREAD, OWRITE};

        for mode in [OREAD, OWRITE] {
            let null = crate::dev::open(chan(crate::cons::NULL_PATH), mode);
            assert_eq!(null.expect("the file opens").mode(), Some(mode));
        }
        let refused = chan(crate::cons::NULL_PATH);
        assert!(crate::dev::open(refused.clone(), OEXEC).is_err());
        assert_eq!(refused.mode(), None);
    }

    /// An exec closes the descriptors marked for it and no others, though they
    /// name the same Chan, which closes once with its last.  A dup is not
    /// marked, and takes the mark off a slot it goes into, and a copy of the
    /// group has the marks.
    #[test]
    fn close_on_exec_is_the_descriptors_own() {
        let _lock = crate::proc::lock_for_test();
        let before = crate::chan::tests::closes();
        let open = |group: &FdGroup| (0..6).map(|fd| group.get(fd).is_ok()).collect::<Vec<_>>();
        let group = FdGroup::new();
        let (shared, other) = (counting_chan(1), counting_chan(2));
        for (chan, marked) in [(&shared, true), (&shared, false), (&other, true), (&other, true)] {
            group.alloc(chan, marked).expect("a free slot");
        }
        drop((shared, other));
        assert_eq!(group.dup(0, u64::MAX), Ok(4));
        assert_eq!(group.dup(1, 3), Ok(3));

        let copy = FdGroup::copy(&group).expect("there is memory");
        for group in [&group, &copy] {
            group.close_on_exec();
            assert_eq!(open(group), [false, true, false, true, true, false]);
        }
        assert_eq!(crate::chan::tests::closes(), before + 1);
        drop((group, copy));
        assert_eq!(crate::chan::tests::closes(), before + 2);
    }

    /// The last reference to a group closes the files it holds: it drops the
    /// Chans in place, with no lock held and interrupts on, running each
    /// file's device close once.  A file another
    /// reference still holds only loses the group's reference, and closes
    /// with the last reference to it.  The process-table lock keeps the
    /// test apart from the other test that counts the device's closes.
    #[test]
    fn the_groups_drop_closes_its_files() {
        let _lock = crate::proc::lock_for_test();
        let before = crate::chan::tests::closes();
        let masked = crate::chan::tests::masked_closes();
        let shared = counting_chan(4);
        let group = FdGroup::with_std(Arc::clone(&shared), counting_chan(5), counting_chan(6));
        drop(group);
        assert_eq!(crate::chan::tests::closes(), before + 2);
        drop(shared);
        assert_eq!(crate::chan::tests::closes(), before + 3);
        assert_eq!(crate::chan::tests::masked_closes(), masked);
    }
}
