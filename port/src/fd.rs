//! The file-descriptor group: the table of open Chans a process's
//! descriptors name, shared between processes by reference count.  A
//! descriptor is an index into the group's fixed table of [`NFD`]
//! slots; a new Chan takes the lowest free slot, and a close frees its
//! slot.  The group is shared as an `Arc<FdGroup>`: a fork without the
//! copy flag shares the group itself, and a fork with it copies the
//! table's descriptors into a group of its own.

use alloc::sync::Arc;

use crate::chan::Chan;
use crate::dev::ERR_BADFD;
use crate::mcslock::IrqLock;

/// The number of descriptors in a group.
pub const NFD: usize = 64;

/// The open files of a group: the fixed table of slots, each holding a
/// Chan or nothing, behind a lock so a group shared between processes
/// keeps one table.
pub struct FdGroup {
    fds: IrqLock<[Option<Arc<Chan>>; NFD]>,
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
            fds[0] = Some(a);
            fds[1] = Some(b);
            fds[2] = Some(c);
        });
        group
    }

    /// A copy of `from`: the same Chans in the same slots, in a group
    /// of its own.  The copy takes both groups' locks nested, with
    /// interrupts masked, across the [`NFD`] clones: bounded latency and
    /// no lock cycle, but a namespace-group copy in T5 should know the
    /// shape, and no Chan drops here, the slots of the new group all
    /// starting empty.
    pub fn copy(from: &FdGroup) -> FdGroup {
        let group = FdGroup::new();
        from.fds.with(|src| {
            group.fds.with(|dst| {
                for (slot, chan) in dst.iter_mut().zip(src.iter()) {
                    *slot = chan.clone();
                }
            })
        });
        group
    }

    /// The Chan the descriptor `fd` names, or an error when it names no
    /// open file.
    pub fn get(&self, fd: u64) -> crate::Result<Arc<Chan>> {
        let fd = fd as usize;
        if fd >= NFD {
            return Err(ERR_BADFD);
        }
        self.fds.with(|fds| fds[fd].clone().ok_or(ERR_BADFD))
    }

    /// Put `chan` in the lowest free descriptor slot, returning the
    /// slot, or an error when the group is full: the group takes its own
    /// reference and the caller keeps its own, so a full group turns the
    /// open away with the Chan's last reference still in the caller's
    /// hands, to drop outside the lock.
    pub fn alloc(&self, chan: &Arc<Chan>) -> crate::Result<usize> {
        self.fds.with(|fds| {
            let Some(fd) = fds.iter().position(|slot| slot.is_none()) else {
                return Err(ERR_BADFD);
            };
            fds[fd] = Some(Arc::clone(chan));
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
            fds[first] = Some(Arc::clone(a));
            fds[second] = Some(Arc::clone(b));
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

    /// Close every descriptor whose Chan was opened with a mode carrying
    /// the flag bit `flag`, as an exec does with the descriptors opened with
    /// the close-on-exec flag that the new program does not inherit.  The
    /// Chans leave their slots under the lock and drop after releasing it,
    /// as [`FdGroup::close`] does, so a device's close, which may sleep,
    /// runs with no lock held.
    pub fn close_flagged(&self, flag: u64) {
        let mut taken: [Option<Arc<Chan>>; NFD] = [const { None }; NFD];
        self.fds.with(|fds| {
            for (slot, chan) in taken.iter_mut().zip(fds.iter_mut()) {
                let flagged = match chan.as_ref() {
                    Some(chan) => chan.mode() & flag != 0,
                    None => false,
                };
                if flagged {
                    *slot = chan.take();
                }
            }
        });
        drop(taken);
    }

    /// Put the Chan the descriptor `oldfd` names into the descriptor
    /// `newfd`, returning the slot: a `newfd` of -1 — `u64::MAX` — takes
    /// the lowest free slot, and a `newfd` naming an open descriptor
    /// replaces it, the Chan that was there leaving the slot under the
    /// lock and dropping after releasing it, as [`FdGroup::close`] does,
    /// so a device's close, which may sleep, runs with no lock held.  The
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
            Ok((slot, fds[slot].replace(Arc::clone(&chan))))
        })?;
        drop(replaced);
        Ok(slot)
    }
}

/// The group's own drop takes every Chan out of the table under the lock
/// and drops them after releasing it, so the device closes the group's
/// files — which may sleep — with no lock held.  A group another process
/// still holds only loses its own references here.
impl Drop for FdGroup {
    fn drop(&mut self) {
        let mut taken: [Option<Arc<Chan>>; NFD] = [const { None }; NFD];
        self.fds.with(|fds| {
            for (slot, chan) in taken.iter_mut().zip(fds.iter_mut()) {
                *slot = chan.take();
            }
        });
        drop(taken);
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

    /// A Chan of the console device for the file `path`.
    fn chan(path: u64) -> Arc<Chan> {
        Chan::new(CONSOLE, crate::chan::Qid { path, version: 0, ty: 0 }, b"cons", 0)
    }

    /// A Chan of the counting device for the file `path`.
    fn counting_chan(path: u64) -> Arc<Chan> {
        Chan::new(crate::dev::COUNTING, crate::chan::Qid { path, version: 0, ty: 0 }, b"counted", 0)
    }

    /// An open takes the lowest free slot, a close frees its slot for the
    /// next open to take, and a descriptor past the table names no file.
    #[test]
    fn open_takes_the_lowest_free_slot() {
        let group = FdGroup::new();
        let a = chan(1);
        let b = chan(2);
        let c = chan(3);
        assert_eq!(group.alloc(&a), Ok(0));
        assert_eq!(group.alloc(&b), Ok(1));
        assert!(Arc::ptr_eq(&group.get(0).expect("slot 0"), &a));
        assert!(Arc::ptr_eq(&group.get(1).expect("slot 1"), &b));
        assert!(group.get(2).is_err());
        assert!(group.get(NFD as u64).is_err());

        assert_eq!(group.close(0), Ok(()));
        assert!(group.close(0).is_err());
        assert_eq!(group.alloc(&c), Ok(0));

        let full = FdGroup::new();
        for path in 0..NFD as u64 {
            assert_eq!(full.alloc(&chan(path)), Ok(path as usize));
        }
        assert!(full.alloc(&chan(99)).is_err());
    }

    /// A copy holds the same Chans in the same slots, so the two groups
    /// share the files but not the table: closing a descriptor in one
    /// leaves the other's slot standing.
    #[test]
    fn copy_shares_the_chans_not_the_table() {
        let group = FdGroup::with_std(chan(1), chan(2), chan(3));
        let copy = FdGroup::copy(&group);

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

        assert_eq!(group.alloc(&chan(4)), Ok(3));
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
        assert_eq!(group.alloc(&cons), Ok(0));
        assert_eq!(group.alloc(&chan(2)), Ok(1));

        assert_eq!(group.dup(0, u64::MAX), Ok(2));
        assert!(Arc::ptr_eq(&group.get(2).expect("the new slot"), &cons));
        assert!(Arc::ptr_eq(&group.get(0).expect("the old slot"), &cons));

        let before = crate::chan::tests::closes();
        let counted = counting_chan(7);
        assert_eq!(group.alloc(&counted), Ok(3));
        drop(counted);
        assert_eq!(group.dup(0, 3), Ok(3));
        assert!(Arc::ptr_eq(&group.get(3).expect("the duped slot"), &cons));
        assert_eq!(crate::chan::tests::closes(), before + 1);

        assert!(group.dup(9, u64::MAX).is_err());
        assert!(group.dup(0, NFD as u64).is_err());
    }

    /// An open keeps its mode in the Chan, so the close-on-exec flag finds
    /// the descriptors opened with it, and only those.  A failed open keeps
    /// nothing.
    #[test]
    fn close_on_exec_closes_what_was_opened_with_it() {
        use crate::syscall::{OCEXEC, OEXEC, OREAD, OWRITE};

        let group = FdGroup::new();
        for mode in [OREAD, OREAD | OCEXEC, OWRITE | OCEXEC, OWRITE] {
            let null = chan(crate::cons::NULL_PATH);
            crate::dev::open(&null, mode).expect("the file opens");
            assert_eq!(null.mode(), mode);
            group.alloc(&null).expect("a free slot");
        }
        group.close_flagged(OCEXEC);
        let open = (0..4).map(|fd| group.get(fd).is_ok());
        assert!(open.eq([true, false, false, true]));

        let refused = chan(crate::cons::NULL_PATH);
        assert!(crate::dev::open(&refused, OEXEC | OCEXEC).is_err());
        assert_eq!(refused.mode(), 0);
    }

    /// The group's own drop closes the files it holds: the last group
    /// reference dropping takes the Chans out under the lock and drops
    /// them after, running each file's device close once.  A file another
    /// reference still holds only loses the group's reference, and closes
    /// with the last reference to it.  The process-table lock keeps the
    /// test apart from the other test that counts the device's closes.
    #[test]
    fn the_groups_drop_closes_its_files() {
        let _lock = crate::proc::lock_for_test();
        let before = crate::chan::tests::closes();
        let shared = counting_chan(4);
        let group = FdGroup::with_std(Arc::clone(&shared), counting_chan(5), counting_chan(6));
        drop(group);
        assert_eq!(crate::chan::tests::closes(), before + 2);
        drop(shared);
        assert_eq!(crate::chan::tests::closes(), before + 3);
    }
}
