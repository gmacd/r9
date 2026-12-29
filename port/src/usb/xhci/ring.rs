//! The rings of TRBs, blocks of 16 bytes: the commands (4.9.3) and each endpoint's
//! transfers (4.9.2), which the driver writes, and the events (4.9.4), which the controller
//! does.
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

/// The TRBs from one address that CRCR can hold to the next, which is 64 bytes on (5.4.5),
/// and how many such places a ring has.
const START_STEP: usize = 64 / TRB_LEN;
pub(super) const STARTS: usize = TRBS / START_STEP;

/// The control word: the cycle bit, a link's sign that the cycle state turns over, and
/// where the type is.
const CYCLE: u32 = 1 << 0;
const LINK_TOGGLE: u32 = 1 << 1;
const TYPE_SHIFT: u32 = 10;
const TYPE: u32 = 0x3f;

/// The type of the TRB that ends a ring which the driver writes (6.4.6).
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
    /// An empty ring at `start` in `memory`, where no control word has a cycle bit.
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

    /// Empty the ring, which is stopped, and have it start again at the next place whose
    /// address CRCR can hold.
    ///
    /// The cycle state is 1 again, and every place gets the cycle bit that isn't valid when
    /// the controller first comes to it: 0 from the start on, and 1 before it, where the
    /// controller comes after the link has turned its state over.  So no old command is
    /// ever run again, and that includes the places passed over.
    ///
    /// Of any [`STARTS`] places that this gives in a row, no two are the same.
    pub fn restart(&mut self, memory: &Shared) {
        let next = self.0.next.next_multiple_of(START_STEP) % TRBS;
        let start = self.0.start;
        for place in 0..TRBS - 1 {
            let bit = if place < next { CYCLE } else { 0 };
            memory.write(start + place * TRB_LEN + CONTROL, bit);
        }
        *self = Self::new(memory, start);
        self.0.next = next;
    }

    /// Where the next command will be, with its cycle state in bit 0, as CRCR takes it.
    /// The ring must be new, or [started again](Self::restart) just now.
    pub fn position(&self, memory: &Shared) -> u64 {
        memory.address(self.0.offset()) | u64::from(self.0.cycle)
    }
}

/// The ring of an endpoint's transfers.  Its last TRB is a link to the first.
///
/// There is no look at how full it is: the driver never has more TRBs on one than fit, and
/// makes a new ring at the same place, with the endpoint stopped, to give some up.
pub(super) struct TransferRing {
    place: Place,

    /// The TRBs without the link.
    len: usize,
}

impl TransferRing {
    /// An empty ring of `bytes` bytes at `start` in `memory`.  The controller must not be
    /// using them.
    pub fn new(memory: &Shared, start: usize, bytes: usize) -> Self {
        memory.clear_part(start, bytes);
        let len = bytes / TRB_LEN - 1;
        let link = start + len * TRB_LEN;
        memory.write(link, memory.address(start));
        memory.write(link + CONTROL, Trb::control_of(LINK) | LINK_TOGGLE);
        Self { place: Place::new(start), len }
    }

    /// A ring that nothing is written to.
    pub const fn none() -> Self {
        Self { place: Place { start: 0, next: 0, cycle: CYCLE }, len: 0 }
    }

    /// Write `trbs`, give them to the controller, and return their addresses.
    ///
    /// The first is given last, so the controller sees all of them or none, though it may
    /// look before the doorbell rings.
    pub fn give<const N: usize>(
        &mut self,
        regs: &impl Registers,
        memory: &Shared,
        trbs: [Trb; N],
    ) -> [u64; N] {
        let mut first = None;
        let addresses = trbs.map(|trb| {
            let at = self.place.offset();
            let control = trb.control | self.place.cycle;
            memory.write(at, trb.parameter);
            memory.write(at + STATUS, trb.status);
            if first.is_none() {
                first = Some((at + CONTROL, control));
            } else {
                memory.write(at + CONTROL, control);
            }
            if self.place.next == self.len - 1 {
                let link = Trb::control_of(LINK) | LINK_TOGGLE | self.place.cycle;
                memory.write(at + TRB_LEN + CONTROL, link);
            }
            self.place.advance(self.len);
            memory.address(at)
        });
        regs.barrier();
        if let Some((at, control)) = first {
            memory.write(at, control);
        }
        addresses
    }

    /// Where the next TRB will be, with its cycle state in bit 0, as an endpoint context
    /// and Set TR Dequeue Pointer take it.
    pub fn position(&self, memory: &Shared) -> u64 {
        memory.address(self.place.offset()) | u64::from(self.place.cycle)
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
