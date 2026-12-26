//! User address segments: the fixed view of a process's user memory.  Each
//! segment is a range of user addresses of one kind, and the address space
//! maps the pages of every segment when the segment is made.
//!
//! The user address limits are constants: user addresses start at
//! [`UTZERO`], and a stack of [`USTACK_SIZE`] bytes sits at the top of the
//! user address space, growing down from [`USTKTOP`].  The top root table
//! index is the machine's recursive entry, so user mappings stop below it.

/// What a segment is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    /// Program text: read and execute.
    Text,
    /// Initialised data: read and write.
    Data,
    /// Zero-filled data: read and write.
    Bss,
    /// The stack: read and write.
    Stack,
}

/// What a segment allows: write and execute.  A mapped user page is always
/// readable: the machine maps every user page readable, so there is no read
/// permission to carry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Perms {
    /// The segment can be written.
    pub write: bool,
    /// The segment can be executed.
    pub exec: bool,
}

impl Perms {
    /// The permissions a segment of `kind` has: text is read and execute,
    /// and every other kind is read and write.  Text is never writable and
    /// executable together.
    pub const fn of(kind: Kind) -> Perms {
        match kind {
            Kind::Text => Perms { write: false, exec: true },
            Kind::Data | Kind::Bss | Kind::Stack => Perms { write: true, exec: false },
        }
    }
}

/// One segment of a user address space: the range `[base, top)` of user
/// addresses, what it is for, and what it allows.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Segment {
    /// What the segment is for.
    pub kind: Kind,
    /// The first address of the segment.
    pub base: usize,
    /// One past the last address of the segment.
    pub top: usize,
    /// What the segment allows.
    pub perms: Perms,
}

impl Segment {
    /// A segment of `[base, top)` of `kind` with `perms`.
    pub const fn new(kind: Kind, base: usize, top: usize, perms: Perms) -> Segment {
        Segment { kind, base, top, perms }
    }

    /// Whether `addr` lies in the segment.
    pub const fn contains(&self, addr: usize) -> bool {
        addr >= self.base && addr < self.top
    }

    /// Whether this segment and `other` share an address.
    pub const fn overlaps(&self, other: &Segment) -> bool {
        self.base < other.top && other.base < self.top
    }

    /// The segment's size in bytes.
    pub const fn size(&self) -> usize {
        self.top - self.base
    }
}

/// The most segments one address space holds.
pub const MAX_SEGMENTS: usize = 8;

/// The first user address: user mappings start here.
pub const UTZERO: usize = 0;

/// The top of a user stack, and of the user address space: the stack grows
/// down from here.  The top root table index is the machine's recursive
/// entry, so user mappings stop below it.
pub const USTKTOP: usize = 0x0000_ff80_0000_0000;

/// The size of a user stack.
pub const USTACK_SIZE: usize = 2 * 1024 * 1024;

/// The segments of one address space: a fixed array of at most
/// [`MAX_SEGMENTS`] segments, kept non-overlapping.
#[derive(Clone, Copy)]
pub struct Segments {
    segs: [Segment; MAX_SEGMENTS],
    len: usize,
}

impl Segments {
    /// An empty set of segments.
    pub const fn new() -> Segments {
        Segments {
            segs: [const { Segment::new(Kind::Data, 0, 0, Perms::of(Kind::Data)) }; MAX_SEGMENTS],
            len: 0,
        }
    }

    /// Add a segment, or `Err` when it overlaps one already held or the set
    /// is full.
    pub fn push(&mut self, seg: Segment) -> Result<(), &'static str> {
        if self.len == MAX_SEGMENTS {
            return Err("segments: too many segments");
        }
        if self.segs[..self.len].iter().any(|held| held.overlaps(&seg)) {
            return Err("segments: segments overlap");
        }
        self.segs[self.len] = seg;
        self.len += 1;
        Ok(())
    }

    /// The segment covering `addr`, or `None` when no segment holds it.
    pub fn find(&self, addr: usize) -> Option<&Segment> {
        self.segs[..self.len].iter().find(|seg| seg.contains(addr))
    }

    /// The segments held, in the order they were pushed.
    pub fn iter(&self) -> core::slice::Iter<'_, Segment> {
        self.segs[..self.len].iter()
    }

    /// The number of segments held.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the set is empty.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl Default for Segments {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mem::PAGE_SIZE_4K;

    const PAGE: usize = PAGE_SIZE_4K;

    fn seg(kind: Kind, base: usize, top: usize) -> Segment {
        Segment::new(kind, base, top, Perms::of(kind))
    }

    /// A pushed segment is found at each address it covers, and at no other
    /// address.
    #[test]
    fn find_finds_the_segment_covering_an_address() {
        let mut segs = Segments::new();
        assert!(segs.is_empty());
        segs.push(seg(Kind::Text, 0x1000, 0x2000)).unwrap();
        segs.push(seg(Kind::Data, 0x2000, 0x3000)).unwrap();

        assert_eq!(segs.len(), 2);
        assert_eq!(segs.find(0x1000).unwrap().kind, Kind::Text);
        assert_eq!(segs.find(0x1fff).unwrap().kind, Kind::Text);
        assert_eq!(segs.find(0x2000).unwrap().kind, Kind::Data);
        assert_eq!(segs.find(0x3000), None);
        assert_eq!(segs.find(0), None);
    }

    /// A segment that shares any address with one already held is refused,
    /// whether it overlaps an end, sits inside, or holds one whole.
    #[test]
    fn push_rejects_overlaps() {
        let mut segs = Segments::new();
        segs.push(seg(Kind::Data, 0x1000, 0x3000)).unwrap();

        assert!(segs.push(seg(Kind::Data, 0x0fff, 0x1001)).is_err());
        assert!(segs.push(seg(Kind::Data, 0x1800, 0x2000)).is_err());
        assert!(segs.push(seg(Kind::Data, 0x0000, 0x4000)).is_err());
        assert!(segs.push(seg(Kind::Data, 0x2fff, 0x3001)).is_err());

        assert_eq!(segs.len(), 1);
        assert!(segs.push(seg(Kind::Data, 0x3000, 0x4000)).is_ok());
        assert_eq!(segs.len(), 2);
    }

    /// The set holds [`MAX_SEGMENTS`] segments; the next push fails and
    /// changes nothing.
    #[test]
    fn push_rejects_the_ninth_segment() {
        let mut segs = Segments::new();
        for i in 0..MAX_SEGMENTS {
            segs.push(seg(Kind::Bss, (i + 1) * 0x1000, (i + 2) * 0x1000)).unwrap();
        }
        assert!(segs.push(seg(Kind::Bss, 0x1_0000, 0x1_1000)).is_err());
        assert_eq!(segs.len(), MAX_SEGMENTS);
    }

    /// The limits leave a stack of [`USTACK_SIZE`] bytes at the top of the
    /// user address space, below the machine's recursive root entry.
    #[test]
    fn limits_fit_a_stack() {
        assert!(USTKTOP > USTACK_SIZE);
        assert!(USTACK_SIZE.is_multiple_of(PAGE));
        assert!(USTKTOP.is_multiple_of(PAGE));
        assert_eq!(
            Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, Perms::of(Kind::Stack))
                .size(),
            USTACK_SIZE
        );
    }
}
