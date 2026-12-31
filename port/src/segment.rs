//! User address segments: the fixed view of a process's user memory.  Each
//! segment is a range of user addresses of one kind, and the address space
//! maps the pages of every segment when the segment is made.
//!
//! The user address limits are constants: user addresses start at
//! [`UZERO`], and a stack of [`USTACK_SIZE`] bytes sits at the top of the
//! user address space, growing down from [`USTKTOP`].  The top root table
//! index is the machine's recursive entry, so user mappings stop below it.
//!
//! The data segment — the [`Bss`](Kind::Bss) segment — is the room a `brk`
//! moves: it starts empty at the end of the program's data, the `end`
//! symbol of the program's linker script, and grows up from it.  Its pages
//! are mapped eagerly, whole pages from its base up, so a checked move in
//! [`brk_move`] carries the page ranges the machine maps and unmaps.

use crate::mem::PAGE_SIZE_4K;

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
    /// The stack of a process that shares the memory of another: read and write.
    Thread,
    /// Memory shared with other processes: read, and write when the attach asked.
    Shared,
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
            Kind::Data | Kind::Bss | Kind::Stack | Kind::Thread | Kind::Shared => {
                Perms { write: true, exec: false }
            }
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

    /// The first address that no other segment may have.  A page below a stack stays free, so that
    /// one that overflows faults.
    pub const fn lowest(&self) -> usize {
        match self.kind {
            Kind::Stack | Kind::Thread => self.base - PAGE_SIZE_4K,
            _ => self.base,
        }
    }

    /// The segment's size in bytes.
    pub const fn size(&self) -> usize {
        self.top - self.base
    }
}

/// The most segments a program has of its own.
pub const MAX_SEGMENTS: usize = 8;

/// The first user address: programs are linked here and nothing is mapped
/// below it.  A user access through a null pointer therefore faults, and no
/// user address the kernel copies to or from is null.
pub const UZERO: usize = 0x1_0000;

/// The top of a user stack, and of the user address space: the stack grows
/// down from here.  The top root table index is the machine's recursive
/// entry, so user mappings stop below it.
pub const USTKTOP: usize = 0x0000_ff80_0000_0000;

/// The size of a user stack.
pub const USTACK_SIZE: usize = 2 * 1024 * 1024;

/// The smallest stack of a process that shares the memory of another.  The largest is
/// [`USTACK_SIZE`].
pub const THREAD_STACK_MIN: usize = 16 * 1024;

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

    /// The segment of `kind` held, or `None` when the set holds none.
    pub fn find_kind(&self, kind: Kind) -> Option<&Segment> {
        self.segs[..self.len].iter().find(|seg| seg.kind == kind)
    }

    /// The segment of `kind` held, or `None` when the set holds none.
    pub fn find_kind_mut(&mut self, kind: Kind) -> Option<&mut Segment> {
        self.segs[..self.len].iter_mut().find(|seg| seg.kind == kind)
    }
}

impl Default for Segments {
    fn default() -> Self {
        Self::new()
    }
}

/// The highest address where `len` bytes, a whole number of pages, fit below the stack in
/// `segs` and between the others there, or `None` when there is no room or no stack.  What is
/// [below](Segment::lowest) a stack stays free.
pub fn room_for<'a>(segs: impl Iterator<Item = &'a Segment> + Clone, len: usize) -> Option<usize> {
    let stack = segs.clone().find(|seg| seg.kind == Kind::Stack)?;
    let mut top = stack.lowest();
    loop {
        let base = top.checked_sub(len).filter(|&base| base >= UZERO)?;
        match segs.clone().find(|seg| seg.lowest() < top && base < seg.top) {
            Some(seg) => top = seg.lowest(),
            None => return Some(base),
        }
    }
}

/// What a [`brk_move`] decided: the new end of the data segment, and the
/// whole pages the machine maps when the move grows the segment or unmaps
/// when it shrinks.  The move changes nothing by itself: the caller maps
/// and unmaps the ranges and sets the segment's end to [`BrkMove::top`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BrkMove {
    /// The new end of the segment: the exact address `brk` was asked for,
    /// which need not be page-aligned.
    pub top: usize,
    /// The whole pages to map when the move grows the segment:
    /// `[round_up_pages(old_top), round_up_pages(new_top))`, empty when the
    /// move does not grow.
    pub grow: (usize, usize),
    /// The whole pages to unmap when the move shrinks the segment:
    /// `[max(round_up_pages(new_top), base), round_up_pages(old_top))`,
    /// empty when the move does not shrink; the page straddling the new end
    /// is kept, so what it holds above the new end stays mapped.
    pub shrink: (usize, usize),
}

impl BrkMove {
    /// The range of whole pages to map, or `None` when the move does not
    /// grow the segment.
    pub fn grow(&self) -> Option<(usize, usize)> {
        (self.grow.0 < self.grow.1).then_some(self.grow)
    }

    /// The range of whole pages to unmap, or `None` when the move does not
    /// shrink the segment.
    pub fn shrink(&self) -> Option<(usize, usize)> {
        (self.shrink.0 < self.shrink.1).then_some(self.shrink)
    }
}

/// The move `brk` makes to the data segment of `segs`, setting its end to
/// `new_top`, or `Err` when the move is refused: the set holds no data
/// segment or no stack segment, the new end is below the segment's initial
/// end, would meet a segment above it, or leaves the user address space.
/// The move itself changes nothing: the caller maps and unmaps the page
/// ranges [`BrkMove`] names and sets the segment's end to `top`.
pub fn brk_move(segs: &Segments, new_top: usize) -> crate::Result<BrkMove> {
    let bss = segs.find_kind(Kind::Bss).ok_or("brk_move: no data segment")?;
    let stack = segs.find_kind(Kind::Stack).ok_or("brk_move: no stack segment")?;
    if new_top < bss.base.max(UZERO) || new_top >= stack.base || new_top > USTKTOP {
        return Err("brk_move: the end is out of the user range");
    }
    if segs.iter().any(|seg| seg.kind != Kind::Bss && seg.base >= bss.base && seg.base < new_top) {
        return Err("brk_move: the end is in another segment");
    }
    let mapped_top = bss.top.next_multiple_of(PAGE_SIZE_4K);
    let grow_to = new_top.next_multiple_of(PAGE_SIZE_4K);
    let shrink_from = new_top.next_multiple_of(PAGE_SIZE_4K).max(bss.base);
    Ok(BrkMove {
        top: new_top,
        grow: if grow_to > mapped_top { (mapped_top, grow_to) } else { (0, 0) },
        shrink: if mapped_top > shrink_from { (shrink_from, mapped_top) } else { (0, 0) },
    })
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
    fn push_rejects_one_segment_too_many() {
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
        const { assert!(USTKTOP - USTACK_SIZE > UZERO) };
        assert!(UZERO.is_multiple_of(PAGE));
        assert!(USTACK_SIZE.is_multiple_of(PAGE));
        assert!(USTKTOP.is_multiple_of(PAGE));
        assert_eq!(
            Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, Perms::of(Kind::Stack))
                .size(),
            USTACK_SIZE
        );
    }

    /// The base a spawned process's data segment starts at: the page after
    /// a page of text at [`UZERO`].
    const BSS_BASE: usize = 0x1_0000;

    /// A segment set shaped like a spawned process: the data segment
    /// `[BSS_BASE, bss_top)` and the stack at the top of the user address
    /// space.
    fn spawned_set(bss_top: usize) -> Segments {
        let mut segs = Segments::new();
        segs.push(seg(Kind::Bss, BSS_BASE, bss_top)).unwrap();
        segs.push(seg(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP)).unwrap();
        segs
    }

    /// A move that grows the segment maps the whole pages from the old
    /// mapped top up, and the new end is the exact address asked for.
    #[test]
    fn brk_move_grows_in_whole_pages() {
        let segs = spawned_set(BSS_BASE);
        let mv = brk_move(&segs, BSS_BASE + 0x2800).unwrap();
        assert_eq!(mv.top, BSS_BASE + 0x2800);
        assert_eq!(mv.grow(), Some((BSS_BASE, BSS_BASE + 0x3000)));
        assert_eq!(mv.shrink(), None);

        let grown = spawned_set(BSS_BASE + 0x2800);
        let mv = brk_move(&grown, BSS_BASE + 0x4200).unwrap();
        assert_eq!(mv.top, BSS_BASE + 0x4200);
        assert_eq!(mv.grow(), Some((BSS_BASE + 0x3000, BSS_BASE + 0x5000)));
        assert_eq!(mv.shrink(), None);
    }

    /// A move that shrinks the segment unmaps the whole pages past the new
    /// end and keeps the page straddling it, whatever the old end was.
    #[test]
    fn brk_move_shrinks_in_whole_pages() {
        let segs = spawned_set(BSS_BASE + 0x2800);
        let mv = brk_move(&segs, BSS_BASE + 0x1800).unwrap();
        assert_eq!(mv.top, BSS_BASE + 0x1800);
        assert_eq!(mv.grow(), None);
        assert_eq!(mv.shrink(), Some((BSS_BASE + 0x2000, BSS_BASE + 0x3000)));

        let aligned = spawned_set(BSS_BASE + 0x3000);
        let mv = brk_move(&aligned, BSS_BASE + 0x1000).unwrap();
        assert_eq!(mv.top, BSS_BASE + 0x1000);
        assert_eq!(mv.shrink(), Some((BSS_BASE + 0x1000, BSS_BASE + 0x3000)));
    }

    /// A move within the page straddling the current end maps and unmaps
    /// nothing, and a move back to the initial end unmaps every mapped
    /// page.
    #[test]
    fn brk_move_within_a_page_and_back_to_the_initial_end() {
        let segs = spawned_set(BSS_BASE + 0x1800);
        let mv = brk_move(&segs, BSS_BASE + 0x1400).unwrap();
        assert_eq!(mv.top, BSS_BASE + 0x1400);
        assert_eq!(mv.grow(), None);
        assert_eq!(mv.shrink(), None);

        let back = brk_move(&segs, BSS_BASE).unwrap();
        assert_eq!(back.top, BSS_BASE);
        assert_eq!(back.grow(), None);
        assert_eq!(back.shrink(), Some((BSS_BASE, BSS_BASE + 0x2000)));
    }

    /// A new end below the segment's initial end is refused: the segment
    /// never moves back past where the program's data ends.
    #[test]
    fn brk_move_refuses_to_go_below_the_initial_end() {
        let segs = spawned_set(BSS_BASE + 0x2000);
        assert!(brk_move(&segs, BSS_BASE - 1).is_err());
        assert!(brk_move(&segs, 0).is_err());
    }

    /// A new end that would meet the stack segment is refused, and one
    /// that stops short of it is allowed.
    #[test]
    fn brk_move_refuses_to_meet_the_stack() {
        let stack_base = USTKTOP - USTACK_SIZE;
        let segs = spawned_set(BSS_BASE);
        assert!(brk_move(&segs, stack_base).is_err());
        assert!(brk_move(&segs, stack_base + 1).is_err());
        let mv = brk_move(&segs, stack_base - 1).unwrap();
        assert_eq!(mv.top, stack_base - 1);
    }

    /// A new end that leaves the user address space is refused.  A spawned
    /// process's stack sits at the top of the space, so the stack check
    /// catches that case first; the set here places the stack above the
    /// top to reach the check itself.
    #[test]
    fn brk_move_refuses_to_leave_the_user_range() {
        let mut segs = Segments::new();
        segs.push(seg(Kind::Bss, BSS_BASE, BSS_BASE)).unwrap();
        segs.push(seg(Kind::Stack, USTKTOP + 0x1000, USTKTOP + 0x2000)).unwrap();
        assert!(brk_move(&segs, USTKTOP + 0x800).is_err());
        assert!(brk_move(&segs, USTKTOP).is_ok());
    }

    /// A set that holds no data segment or no stack segment refuses every
    /// move: a process that holds neither has no room `brk` can move.
    #[test]
    fn brk_move_refuses_a_set_without_a_data_or_stack_segment() {
        let mut no_bss = Segments::new();
        no_bss.push(seg(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP)).unwrap();
        assert!(brk_move(&no_bss, BSS_BASE).is_err());

        let mut no_stack = Segments::new();
        no_stack.push(seg(Kind::Bss, BSS_BASE, BSS_BASE)).unwrap();
        assert!(brk_move(&no_stack, BSS_BASE).is_err());

        assert!(brk_move(&Segments::new(), BSS_BASE).is_err());
    }

    /// Room is found from below the stack down, between what is there.
    #[test]
    fn room_is_below_the_stack() {
        let set = |bases: &[usize]| {
            let mut segs = spawned_set(BSS_BASE);
            for &base in bases {
                segs.push(seg(Kind::Shared, base, base + 0x2000)).unwrap();
            }
            segs
        };
        let top = USTKTOP - USTACK_SIZE - PAGE_SIZE_4K;
        let (high, middle, low) = (top - 0x2000, top - 0x4000, top - 0x6000);
        assert_eq!(room_for(set(&[]).iter(), 0x2000), Some(high));
        assert_eq!(room_for(set(&[high]).iter(), 0x2000), Some(middle));
        assert_eq!(room_for(set(&[low, high]).iter(), 0x2000), Some(middle));
        assert_eq!(room_for(set(&[low, high]).iter(), 0x3000), Some(low - 0x3000));
        assert_eq!(room_for(set(&[]).iter(), USTKTOP), None);
        assert_eq!(room_for(Segments::new().iter(), 1), None);
    }
}
