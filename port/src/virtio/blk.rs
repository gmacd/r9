//! The block device (VIRTIO 5.2) as a [`Disk`].
//!
//! A request has one of [`SLOTS`] slots, whose memory in the shared block is a page for
//! the data and [`EXTRA_LEN`] bytes for the request's header and status.  Three
//! descriptors that belong to the slot name them: the header, the data and the status.
//! So a request is of at most one page, and its data is copied between that page and the
//! caller's memory, which the device never sees.
//!
//! The block is, in pages: the queue, then from [`EXTRAS`] on the headers and statuses,
//! and a page of data for each slot.
//!
//! # Waiting
//!
//! A process waits for a slot, and then for the device.  The first wait can be interrupted:
//! nothing has begun.  The second can't: the device has the slot's memory until it says
//! otherwise, and it soon does.  So a slot always goes back by the process that took it,
//! after the device is done with it, and a killed process leaves nothing behind.  A device
//! that never answers holds its callers for ever, also one that says that it needs a reset
//! or loses count in the used ring, of which the console is told once.
//!
//! One interrupt-masking lock guards the queue and the slots' states.  It is a leaf, which
//! sleep conditions take under the process table lock.  The interrupt handler changes the
//! states under it, and wakes after releasing it; a process that is not asleep by then
//! finds its slot [`Done`](Slot::Done) when it tests its condition.  The lock on `turn` comes
//! before both, and is not held while the device works.  None of this relies on there being
//! one CPU.
//!
//! # Features
//!
//! Besides VERSION_1 the driver takes RO, BLK_SIZE and FLUSH.  It takes none of the others:
//!
//! - SIZE_MAX would matter only if it were below a page, the most a buffer has here.  Such
//!   a limit is not seen, and the device may fail the requests that break it.
//! - SEG_MAX, GEOMETRY and TOPOLOGY say nothing that matters to a request with one buffer
//!   of data.
//! - MQ, INDIRECT_DESC, EVENT_IDX, RING_PACKED, IN_ORDER, NOTIFICATION_DATA and
//!   NOTIF_CONFIG_DATA are for more speed than this needs.
//! - DISCARD, WRITE_ZEROES, SECURE_ERASE, LIFETIME, CONFIG_WCE and RING_RESET have no user.
//! - SR_IOV is for PCI.
//! - ACCESS_PLATFORM is for a device behind an IOMMU, which the kernel does not drive.
//! - ORDER_PLATFORM is for a device that needs the barriers of hardware.  [`Registers`] has
//!   those, but no such device has been tried.  One may refuse to start without it.

use super::queue::{self, Buffer, QUEUE_LEN, Queue, SIZE_MAX, Shared};
use super::{CONFIG, CONFIG_CHANGE, DEVICE_NEEDS_RESET, DRIVER_OK, Registers, STATUS};
use crate::devsd::{Disk, Geometry, PIECE};
use crate::mcslock::IrqLock;
use crate::mem::PAGE_SIZE_4K;
use crate::println;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use core::sync::atomic::{AtomicBool, Ordering};

/// The error string for a request that the device could not do.
pub const ERR_IO: &str = "disk i/o error";

/// The error string for a request that the device does not know.
pub const ERR_UNKNOWN: &str = "the disk does not support that";

/// The feature bits (5.2.3).
const RO: u64 = 1 << 5;
const BLK_SIZE: u64 = 1 << 6;
const FLUSH: u64 = 1 << 9;

/// The configuration's fields (5.2.4).
const CAPACITY: usize = CONFIG;
const BLOCK_SIZE: usize = CONFIG + 0x14;

/// The unit of the capacity and of a request's sector, whatever the block size (5.2.4).
const UNIT: usize = 512;

/// The descriptors of a slot.
const CHAIN: usize = 3;

/// The requests there can be at once, for as many descriptors as the queue has at most.
pub const SLOTS: usize = SIZE_MAX / CHAIN;

/// Where the headers and statuses are, and the bytes a slot has there: the header's 16,
/// then the status.
const EXTRAS: usize = QUEUE_LEN;
const EXTRA_LEN: usize = 32;
const HEADER_LEN: usize = 16;
const _: () = assert!(EXTRAS + SLOTS * EXTRA_LEN <= PAGE_SIZE_4K && PIECE == PAGE_SIZE_4K);

/// The bytes of memory that a device shares.
pub const SHARED_LEN: usize = (1 + SLOTS) * PAGE_SIZE_4K;

/// The values of the status (5.2.6), and one that the device never writes.
const OK: u8 = 0;
const UNSUPPORTED: u8 = 2;
const UNWRITTEN: u8 = 0xff;

/// What a request does, by the type in its header (5.2.6).
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Read = 0,
    Write = 1,
    Flush = 4,
}

/// Who has a slot.
#[derive(Clone, Copy, PartialEq)]
enum Slot {
    Free,
    /// A process that is filling it or reading what is there.
    Taken,
    /// The device, which must write this many bytes.
    Asked(usize),
    /// The process again, with the result of its request.
    Done(crate::Result<()>),
}

struct State {
    queue: Queue,
    slots: [Slot; SLOTS],
}

/// One block device.
pub struct Block<R> {
    regs: R,
    memory: Shared,
    geometry: Geometry,
    can_flush: bool,

    /// The slots in use, which is fewer than [`SLOTS`] when the device's queue is short.
    slots: usize,
    state: IrqLock<State>,

    /// The turn to wait for a slot on `free`.
    turn: QLock<()>,
    free: Rendez,
    done: [Rendez; SLOTS],

    /// Whether the console was told that the device needs a reset, and that it lost count.
    told_of_reset: AtomicBool,
    told_of_index: AtomicBool,
}

impl<R: Registers> Block<R> {
    /// Start the block device behind `regs`, which is reset first.  `allocate` gives
    /// [`SHARED_LEN`] bytes, and is called at most once, when only it can still fail.
    /// The device is given up on an error.  Its interrupt must call
    /// [`interrupt`](Block::interrupt) before the first request, and so must the caller
    /// once that is enabled, for what the device had to say before.
    pub fn start(
        regs: R,
        allocate: impl FnOnce() -> crate::Result<Shared>,
    ) -> crate::Result<Block<R>> {
        let started = Self::prepare(&regs, allocate);
        let (queue, memory, geometry, can_flush) = started.inspect_err(|_| super::fail(&regs))?;
        super::add_status(&regs, DRIVER_OK);
        Ok(Block {
            regs,
            memory,
            geometry,
            can_flush,
            slots: usize::from(queue.size) / CHAIN,
            state: IrqLock::new("virtio-blk", State { queue, slots: [Slot::Free; SLOTS] }),
            turn: QLock::new(()),
            free: Rendez::new(),
            done: [const { Rendez::new() }; SLOTS],
            told_of_reset: AtomicBool::new(false),
            told_of_index: AtomicBool::new(false),
        })
    }

    /// The steps of the start before the device is live.
    fn prepare(
        regs: &R,
        allocate: impl FnOnce() -> crate::Result<Shared>,
    ) -> crate::Result<(Queue, Shared, Geometry, bool)> {
        let features = super::negotiate(regs, RO | BLK_SIZE | FLUSH)?;
        let (units, block_size) = super::read_config(regs, || {
            let units = u64::from(regs.read32(CAPACITY + 4)) << 32 | regs.read32(CAPACITY) as u64;
            (units, if features & BLK_SIZE != 0 { regs.read32(BLOCK_SIZE) as usize } else { UNIT })
        })?;
        if !block_size.is_power_of_two() || !(UNIT..=PIECE).contains(&block_size) {
            return Err("the disk's block size is not from 512 to 4096");
        }
        if units > u64::MAX / UNIT as u64 {
            return Err("the disk's size is out of range");
        }
        let geometry = Geometry {
            sectors: units / (block_size / UNIT) as u64,
            sector_size: block_size,
            is_read_only: features & RO != 0,
        };
        let (queue, memory) = Queue::set_up(regs, CHAIN, allocate)?;
        Ok((queue, memory, geometry, features & FLUSH != 0))
    }

    /// Take the device's interrupt: finish the requests it is done with, and wake who
    /// waits for them.  An interrupt for nothing does nothing.
    pub fn interrupt(&self) {
        let events = super::acknowledge_interrupt(&self.regs);
        if events == 0 {
            return;
        }
        if events & CONFIG_CHANGE != 0 && self.regs.read32(STATUS) & DEVICE_NEEDS_RESET != 0 {
            tell_once(&self.told_of_reset, "the device needs a reset");
        }
        self.regs.barrier();
        let (done, end) = self.state.with_leaf(|state| self.finish(state));
        if let Err(err) = end {
            tell_once(&self.told_of_index, err);
        }
        for (_, rendez) in self.done.iter().enumerate().filter(|(n, _)| done & 1 << n != 0) {
            rendez.wakeup();
        }
    }

    /// Mark the requests that the device is done with, and give their slots as bits, and
    /// whether the used ring made sense.  What names no request of the device's is passed
    /// over.
    fn finish(&self, state: &mut State) -> (u32, crate::Result<()>) {
        let mut done = 0;
        for _ in 0..state.queue.size {
            let used = match state.queue.take_used(&self.regs, &self.memory) {
                Ok(Some(used)) => used,
                Ok(None) => break,
                Err(err) => return (done, Err(err)),
            };
            let (n, first) = (used.head as usize / CHAIN, used.head as usize % CHAIN);
            if let (0, Some(slot)) = (first, state.slots.get_mut(n))
                && let Slot::Asked(least) = *slot
            {
                *slot = Slot::Done(match self.memory.read(status_at(n)) {
                    OK if used.len as usize >= least => Ok(()),
                    UNSUPPORTED => Err(ERR_UNKNOWN),
                    _ => Err(ERR_IO),
                });
                done |= 1 << n;
            }
        }
        (done, Ok(()))
    }

    /// Run `f` with a slot, waiting for one if need be, or fail when that wait is
    /// interrupted.
    fn with_slot<T>(&self, f: impl FnOnce(usize) -> crate::Result<T>) -> crate::Result<T> {
        let is_free = |slot: &Slot| *slot == Slot::Free;
        let n = self.turn.with_interruptible(|_| {
            loop {
                let taken = self.state.with_leaf(|state| {
                    let n = state.slots[..self.slots].iter().position(is_free)?;
                    state.slots[n] = Slot::Taken;
                    Some(n)
                });
                if let Some(n) = taken {
                    return Ok(n);
                }
                self.free.sleep(|| {
                    self.state.with_leaf(|state| state.slots[..self.slots].iter().any(is_free))
                })?;
            }
        })?;
        let result = f(n);
        self.give_back(n);
        result
    }

    /// Free the slot `n`, and wake who waits for one.
    fn give_back(&self, n: usize) {
        self.state.with_leaf(|state| state.slots[n] = Slot::Free);
        self.free.wakeup();
    }

    /// Have the device do `kind` with `len` bytes of the slot `n`'s page at the disk's
    /// `sector`, and sleep until it has.
    fn request(&self, n: usize, kind: Kind, sector: u64, len: usize) -> crate::Result<()> {
        let header = extra_at(n);
        self.memory.write(header, kind as u32);
        self.memory.write(header + 4, 0u32);
        self.memory.write(header + 8, sector * (self.geometry.sector_size / UNIT) as u64);
        self.memory.write(status_at(n), UNWRITTEN);

        let is_read = kind == Kind::Read;
        let header = Buffer { offset: header, len: HEADER_LEN, is_written: false };
        let data = Buffer { offset: page_at(n), len, is_written: is_read };
        let status = Buffer { offset: status_at(n), len: 1, is_written: true };
        let head = (n * CHAIN) as u16;
        if kind == Kind::Flush {
            queue::describe(&self.memory, head, &[header, status]);
        } else {
            queue::describe(&self.memory, head, &[header, data, status]);
        }

        self.state.with_leaf(|state| {
            state.slots[n] = Slot::Asked(if is_read { len + 1 } else { 1 });
            state.queue.offer(&self.regs, &self.memory, head);
        });
        queue::notify(&self.regs, &self.memory);
        let result = || {
            self.state.with_leaf(|state| match state.slots[n] {
                Slot::Done(result) => Some(result),
                _ => None,
            })
        };
        self.done[n].sleep_uninterrupted(|| result().is_some());
        result().expect("only its process takes a slot back")
    }
}

/// Say on the console what is wrong with a device, unless `told` says that it was said.
fn tell_once(told: &AtomicBool, what: &str) {
    if !told.swap(true, Ordering::Relaxed) {
        println!("virtio-blk: {what}; its requests may never end");
    }
}

/// Where the header, the status and the page of the slot `n` are.
fn extra_at(n: usize) -> usize {
    EXTRAS + n * EXTRA_LEN
}

fn status_at(n: usize) -> usize {
    extra_at(n) + HEADER_LEN
}

fn page_at(n: usize) -> usize {
    (1 + n) * PAGE_SIZE_4K
}

impl<R: Registers + Sync> Disk for Block<R> {
    fn geometry(&self) -> Geometry {
        self.geometry
    }

    fn read(&self, sector: u64, skip: usize, buf: &mut [u8]) -> crate::Result<()> {
        let len = (skip + buf.len()).next_multiple_of(self.geometry.sector_size);
        self.geometry.check(sector, len)?;
        self.with_slot(|n| {
            self.request(n, Kind::Read, sector, len)?;
            self.memory.copy_out(page_at(n) + skip, buf);
            Ok(())
        })
    }

    fn write(&self, sector: u64, data: &[u8]) -> crate::Result<()> {
        self.geometry.check(sector, data.len())?;
        self.with_slot(|n| {
            self.memory.copy_in(page_at(n), data);
            self.request(n, Kind::Write, sector, data.len())
        })
    }

    /// A device that offers no flush has nothing to flush (5.2.5.1).
    fn flush(&self) -> crate::Result<()> {
        if !self.can_flush {
            return Ok(());
        }
        self.with_slot(|n| self.request(n, Kind::Flush, 0, 0))
    }
}

#[cfg(test)]
impl<R: Registers> Block<R> {
    /// Take every slot, for processes that a test does without.
    pub(super) fn take_all(&self) {
        self.state.with_leaf(|state| state.slots = [Slot::Taken; SLOTS]);
    }

    /// Give the slot `n` back for one of them.
    pub(super) fn give(&self, n: usize) {
        self.give_back(n);
    }

    /// Have the indexes of the rings begin at `index`.
    pub(super) fn set_indexes(&self, index: u16) {
        self.state.with_leaf(|state| (state.queue.available, state.queue.used) = (index, index));
    }

    pub(super) fn slots(&self) -> usize {
        self.slots
    }

    /// Whether the console was told that the device needs a reset, and that it lost count.
    pub(super) fn told(&self) -> (bool, bool) {
        (self.told_of_reset.load(Ordering::Relaxed), self.told_of_index.load(Ordering::Relaxed))
    }

    /// How many slots are not free.
    pub(super) fn busy(&self) -> usize {
        self.state.with_leaf(|state| state.slots.iter().filter(|slot| **slot != Slot::Free).count())
    }
}
