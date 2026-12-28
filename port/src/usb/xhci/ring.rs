//! The two rings of TRBs, blocks of 16 bytes, that every controller has: the commands
//! (4.9.3), which the driver writes, and the events (4.9.4), which the controller does.
//!
//! Whose a TRB is, its cycle bit says.  Both sides start with a cycle state of 1 in
//! memory of zeros, and turn theirs over where the ring begins again.  A TRB belongs to
//! the reader when its bit is as the reader's state.  So that word is written last and
//! read first, with a barrier between it and the others.

use crate::dma::{Registers, Shared};

/// The bytes of a TRB, and where its words are.
pub(super) const TRB_LEN: usize = 16;
const STATUS: usize = 8;
const CONTROL: usize = 12;

/// The TRBs of a ring, and its bytes: a page, which crosses no boundary that counts.
pub(super) const TRBS: usize = 256;
pub(super) const RING_LEN: usize = TRBS * TRB_LEN;

/// What an address in CRCR is a multiple of (5.4.5): every fourth TRB is.
const RING_ALIGN: usize = 64;

/// The control word: the cycle bit, a link's sign that the cycle state turns over, and
/// where the type is.
const CYCLE: u32 = 1 << 0;
const LINK_TOGGLE: u32 = 1 << 1;
const TYPE_SHIFT: u32 = 10;
const TYPE: u32 = 0x3f;

/// The type of the TRB that ends a ring of commands (6.4.6).
const LINK: u32 = 6;

/// A transfer request block (6.4), without the cycle bit.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Trb {
    pub parameter: u64,
    pub status: u32,
    pub control: u32,
}

impl Trb {
    /// The control word of the type `kind`.
    pub const fn control_of(kind: u32) -> u32 {
        kind << TYPE_SHIFT
    }

    pub fn kind(&self) -> u32 {
        self.control >> TYPE_SHIFT & TYPE
    }
}

/// How far a side is in a ring that starts at `start` in the shared memory.
struct Place {
    start: usize,
    next: usize,
    cycle: u32,
}

impl Place {
    fn new(start: usize) -> Self {
        Self { start, next: 0, cycle: CYCLE }
    }

    fn offset(&self) -> usize {
        self.start + self.next * TRB_LEN
    }

    /// Go on by one TRB in a ring of `len`.
    fn advance(&mut self, len: usize) {
        self.next += 1;
        if self.next == len {
            self.next = 0;
            self.cycle ^= CYCLE;
        }
    }
}

/// The ring of commands.  Its last TRB is a link to the first (6.4.4.1).
///
/// There is no look at how full it is: the driver has one command on it at a time.
pub(super) struct CommandRing(Place);

impl CommandRing {
    /// An empty ring at `start` in `memory`, which is all zeros.
    pub fn new(memory: &Shared, start: usize) -> Self {
        let link = start + (TRBS - 1) * TRB_LEN;
        memory.write(link, memory.address(start));
        memory.write(link + CONTROL, Trb::control_of(LINK) | LINK_TOGGLE);
        Self(Place::new(start))
    }

    /// Write `trb`, give it to the controller, and return its address.  With the last
    /// one before the link, the link is given too.
    pub fn push(&mut self, regs: &impl Registers, memory: &Shared, trb: Trb) -> u64 {
        let at = self.0.offset();
        memory.write(at, trb.parameter);
        memory.write(at + STATUS, trb.status);
        regs.barrier();
        memory.write(at + CONTROL, trb.control | self.0.cycle);
        if self.0.next == TRBS - 2 {
            let link = at + TRB_LEN;
            memory.write(link + CONTROL, Trb::control_of(LINK) | LINK_TOGGLE | self.0.cycle);
        }
        self.0.advance(TRBS - 1);
        memory.address(at)
    }

    /// Pass over the places up to the next one whose address CRCR can hold, while the ring
    /// is stopped.  The controller goes on from there, so nothing reads what they hold.
    pub fn align(&mut self) {
        while !self.0.offset().is_multiple_of(RING_ALIGN) {
            self.0.advance(TRBS - 1);
        }
    }

    /// Where the next command will be, with its cycle state in bit 0, as CRCR takes it.
    /// The ring must be [aligned](Self::align), or new.
    pub fn position(&self, memory: &Shared) -> u64 {
        memory.address(self.0.offset()) | u64::from(self.0.cycle)
    }
}

/// The ring of events, which has no link: the segment table says how long it is.
pub(super) struct EventRing(Place);

impl EventRing {
    /// An empty ring at `start` in memory that is all zeros.
    pub fn new(start: usize) -> Self {
        Self(Place::new(start))
    }

    /// The next event, if there is one.
    pub fn take(&mut self, regs: &impl Registers, memory: &Shared) -> Option<Trb> {
        let at = self.0.offset();
        let control: u32 = memory.read(at + CONTROL);
        if control & CYCLE != self.0.cycle {
            return None;
        }
        regs.barrier();
        self.0.advance(TRBS);
        Some(Trb { parameter: memory.read(at), status: memory.read(at + STATUS), control })
    }

    /// Where the next event will be, as ERDP takes it.
    pub fn position(&self, memory: &Shared) -> u64 {
        memory.address(self.0.offset())
    }
}
