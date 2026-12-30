use super::exit::check_interrupted;
use super::text::{Edition, Hold, is_text};
use super::*;
use crate::arch::{aspace_copy_in, aspace_free, aspace_make, aspace_map, aspace_switch};
use crate::dev::ERR_BADADDR;
use crate::elf::{Executable, HEADER_LEN, Header, Load, MACHINE};
use crate::mem::PAGE_SIZE_4K;
use crate::segment::{Kind, MAX_SEGMENTS, Perms, Segment, Segments, USTACK_SIZE, USTKTOP};
use crate::syscall::{IOUNIT, bounce_buffer};
use crate::umem::copy_in;

/// The most bytes of a new stack that a program's arguments take, each with its [`PAIR_LEN`]
/// bytes in the array: a quarter, so that the program has the rest.
pub const ARGS_MAX: usize = USTACK_SIZE / 4;

/// The error string for arguments that take more than [`ARGS_MAX`].
pub const ERR_MANYARGS: &str = "too many arguments";

/// The error string for a file that ends before what its headers name.
pub const ERR_CUT_SHORT: &str = "load: the file ends early";

/// The error string for a file that changed while the rest of a program was read whose text
/// another process had read before.
pub const ERR_CHANGED: &str = "load: the file changed";

/// The error string for a machine that has no address space left, or no page to start one with.
pub(super) const ERR_NOSPACE: &str = "load: cannot make the address space";

/// The error string for a load that finds no page.
pub(super) const ERR_NOPAGES: &str = "load: out of memory for pages";

/// The most bytes a load maps in one call, which zeroes them with interrupts
/// masked: 64 pages.
const MAP_MOST: usize = 64 * PAGE_SIZE_4K;

/// The user stack of every image.
const STACK: Segment =
    Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, Perms::of(Kind::Stack));

/// What a program is started with: `first`, which the kernel has, and then `count` arguments that
/// the caller of an exec has, whose (pointer, length) pairs start at the user address `pairs`.
pub struct Arguments<'a> {
    pub first: &'a [&'a [u8]],
    pub pairs: usize,
    pub count: usize,
}

/// One of the [`Arguments`]: bytes of the kernel's, or an address and a length of the caller's.
#[derive(Clone, Copy)]
enum Argument<'a> {
    Kernel(&'a [u8]),
    User(usize, usize),
}

impl<'a> Arguments<'a> {
    /// How many there are.
    fn len(&self) -> usize {
        self.first.len().saturating_add(self.count)
    }

    /// Read the pairs of the arguments from `start` on into `pairs`, except of those that the kernel
    /// has.
    fn read_pairs(&self, start: usize, pairs: &mut [u8]) -> crate::Result<()> {
        let skipped = self.first.len().saturating_sub(start) * PAIR_LEN;
        let Some(pairs) = pairs.get_mut(skipped..).filter(|pairs| !pairs.is_empty()) else {
            return Ok(());
        };
        let at = start.saturating_sub(self.first.len()) * PAIR_LEN;
        let at = self.pairs.checked_add(at).ok_or(ERR_BADADDR)?;
        copy_in(at, pairs).map_err(|_| ERR_BADADDR)
    }

    /// Argument `i`, whose pair is `pair` when the caller has it.
    fn get(&self, i: usize, pair: &[u8]) -> Argument<'a> {
        let word = |bytes: &[u8]| usize::from_le_bytes(bytes.try_into().expect("eight bytes"));
        let (addr, len) = pair.split_at(PAIR_LEN / 2);
        self.first.get(i).map_or(Argument::User(word(addr), word(len)), |arg| Argument::Kernel(arg))
    }
}

impl Argument<'_> {
    fn len(self) -> usize {
        match self {
            Argument::Kernel(bytes) => bytes.len(),
            Argument::User(_, len) => len,
        }
    }

    /// Fill `buf` with the bytes from `at` on, of which there are as many.
    fn read(self, at: usize, buf: &mut [u8]) -> crate::Result<()> {
        match self {
            Argument::Kernel(bytes) => buf.copy_from_slice(&bytes[at..at + buf.len()]),
            Argument::User(addr, _) => {
                let addr = addr.checked_add(at).ok_or(ERR_BADADDR)?;
                copy_in(addr, buf).map_err(|_| ERR_BADADDR)?;
            }
        }
        Ok(())
    }
}

/// A user image loaded into a fresh address space: the space itself, the hold on
/// the text it maps, the file it came from when that is an open one, the segments it holds, the
/// address the program enters at, the stack
/// pointer it enters with, and the argument count and argument array
/// address its entry takes in x0 and x1, and the arguments as the process
/// keeps them.
pub struct Loaded {
    pub aspace: AddrSpace,
    pub text: Option<Hold>,
    pub file: Option<Arc<Chan>>,
    pub segments: Segments,
    pub entry: usize,
    pub sp: usize,
    pub argc: usize,
    pub argv: usize,
    pub args: Args,
}

impl Loaded {
    /// Free the image, which nobody will run, as [`discard_aspace`] does, and then let go of
    /// its text and its file.
    pub fn discard(self) {
        discard_aspace(self.aspace);
        drop((self.text, self.file));
    }
}

/// A file that holds a program, which [`load_program`] reads a piece at a time.
pub trait Image {
    /// Read up to `buf.len()` bytes of the file at `offset` into `buf` and
    /// return the number read, which may be fewer; zero is the end of the
    /// file.  This may sleep.
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize>;

    /// What the file holds now, or `None`, which is the default, for one that can't tell.
    /// This may sleep.
    fn edition(&self) -> Option<Edition> {
        None
    }
}

/// A file that is in memory whole.
impl Image for &[u8] {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let start = usize::try_from(offset).unwrap_or(self.len()).min(self.len());
        let n = buf.len().min(self.len() - start);
        buf[..n].copy_from_slice(&self[start..start + n]);
        Ok(n)
    }
}

/// Read some of `image` at `offset` into `buf`, which is not empty, and return
/// how much.  The end of the file is an error, since only bytes the headers name
/// are asked for, and so is a count that is more than `buf` holds.  A process that must
/// not stay asleep stops here though its read did not have to sleep.
pub(super) fn read_some(image: &dyn Image, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let n = image.read_at(offset, buf)?;
    check_interrupted()?;
    match n {
        0 => Err(ERR_CUT_SHORT),
        n if n > buf.len() => Err("load: a read gave more than was asked for"),
        n => Ok(n),
    }
}

/// Fill `buf` from `image` at `offset`, in as many reads as that takes.  The
/// range must not wrap.
fn read_full(image: &dyn Image, offset: u64, buf: &mut [u8]) -> crate::Result<()> {
    let mut done = 0;
    while done < buf.len() {
        done += read_some(image, offset + done as u64, &mut buf[done..])?;
    }
    Ok(())
}

/// Load a static ELF64 image into a fresh address space: read and parse its
/// headers, build an address space from its `PT_LOAD` segments and the user
/// stack, read the file bytes in, and place `args` at the top of the new stack, as
/// [`place_args`] says.
/// A segment that executes becomes a text segment, mapped read-execute and
/// never writable; every other segment
/// becomes a data segment, mapped read-write and never executable, and the
/// tail of one whose memory size exceeds its file size is left zeroed by
/// the mapping.
///
/// The file is read through one heap buffer of [`IOUNIT`] bytes, and no lock is
/// held, so loads run side by side and one whose file does not answer holds up
/// no other.  The size of a program is bounded only by the user address space
/// and the free pages.  No address space is made until the headers have been
/// read and the segments found to fit, and a page is mapped only when the bytes
/// for it have come.  On any failure the space built so far is discarded with
/// [`discard_aspace`] and the error returned.  Whoever has the file open adds that to what is
/// loaded.
///
/// `edition` is what the file held before the first read of it, whoever made that.  With one,
/// the text is shared, as [`text`](super::text) says: that of a process that runs the same is
/// taken and only the rest is read, and one that was read here is offered to others at the
/// end, unless the file has changed by then.  A change while the rest is read for a text that
/// was taken fails the load with [`ERR_CHANGED`], since the two do not go together, and the
/// caller loads the file again with no edition.
///
/// A load stops between two reads for whatever would interrupt a sleep, and fails
/// with [`ERR_INTERRUPTED`](crate::dev::ERR_INTERRUPTED).  The exec returns to the
/// old program, which is as it was, and there a process that was killed ends and
/// one with a note takes it.
///
/// The arguments go from the caller's memory to the new stack through the same buffer, so however
/// many there are the kernel holds no more memory for them.
pub fn load_program(
    image: &dyn Image,
    edition: Option<Edition>,
    args: &Arguments,
) -> crate::Result<Loaded> {
    let mut buf = bounce_buffer(IOUNIT)?;
    let parsed = read_headers(image, &mut buf);
    let exec = parsed.as_ref().map_err(|err| *err)?;
    let mut segments = Segments::new();
    lay_out(exec, &mut segments)?;
    let aspace = aspace_make().ok_or(ERR_NOSPACE)?;
    let (text, Placed { sp, argv, args: kept }) =
        match fill(aspace, exec.loads(), image, edition, args, &mut buf) {
            Ok(filled) => filled,
            Err(err) => {
                discard_aspace(aspace);
                return Err(err);
            }
        };
    let (text, entry) = (Some(text), exec.entry());
    let argc = args.len();
    Ok(Loaded { aspace, text, file: None, segments, entry, sp, argc, argv, args: kept })
}

/// Do as [`load_program`] does for a program that the kernel itself starts with `args`.
pub fn load_image(
    image: &dyn Image,
    edition: Option<Edition>,
    args: &[&[u8]],
) -> crate::Result<Loaded> {
    load_program(image, edition, &Arguments { first: args, pairs: 0, count: 0 })
}

/// Fill the new space `aspace` as [`load_program`] says, and return the hold on its text, which
/// is mapped last, and what [`place_args`] gives.  After a failure `aspace` maps no text.
fn fill(
    aspace: AddrSpace,
    loads: &[Load],
    image: &dyn Image,
    edition: Option<Edition>,
    args: &Arguments,
    buf: &mut [u8],
) -> crate::Result<(Hold, Placed)> {
    let found = edition.and_then(|edition| Hold::find(edition, loads));
    let is_found = found.is_some();
    let mut text = match found {
        Some(text) => text,
        None => Hold::read(image, edition, loads, buf)?,
    };
    for load in loads.iter().filter(|load| !is_text(load)) {
        fill_segment(aspace, load, image, buf)?;
    }
    map_pages(aspace, STACK.base, STACK.top, STACK.perms)?;
    let placed = place_args(aspace, args, buf)?;
    if let Some(edition) = edition {
        let is_same = image.edition().is_some_and(|now| now.is(&edition));
        check_interrupted()?;
        match (is_found, is_same) {
            (true, false) => return Err(ERR_CHANGED),
            (false, true) => text = text.offer(),
            _ => {}
        }
    }
    if text.map(aspace) { Ok((text, placed)) } else { Err(ERR_NOPAGES) }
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

/// The bytes of one (pointer, length) pair of the argument array.
pub const PAIR_LEN: usize = 2 * core::mem::size_of::<u64>();

/// What [`place_args`] leaves: the stack pointer to enter with, the address of the argument array,
/// and the arguments as the process keeps them.
struct Placed {
    sp: usize,
    argv: usize,
    args: Args,
}

/// How many pairs [`place_args`] reads at once.
const PAIRS_AT_ONCE: usize = 128;

/// Most of the buffer is for the text.
const _: () = assert!(PAIRS_AT_ONCE * PAIR_LEN <= IOUNIT / 2);

/// Place `args` in the new stack of `aspace`: the array of (pointer, length) pairs at the top, and
/// the bytes of each argument below those of the one before.  The stack pointer is below them
/// all, 16-byte aligned.  Fails with [`ERR_MANYARGS`] when they need more than [`ARGS_MAX`].
///
/// All goes through `buf`, as much at a time as it holds, since each change between the caller's
/// space and the new one costs a flush of the TLB.  A pair is read only once, as memory that
/// the caller shares with others may change meanwhile.
fn place_args(aspace: AddrSpace, args: &Arguments, buf: &mut [u8]) -> crate::Result<Placed> {
    let array_len = args.len().checked_mul(PAIR_LEN).filter(|&len| len <= ARGS_MAX);
    let argv = STACK.top - array_len.ok_or(ERR_MANYARGS)?;
    let bottom = STACK.top - ARGS_MAX;
    let (pairs, text) = buf.split_at_mut(PAIRS_AT_ONCE * PAIR_LEN);
    let mut text = Text { aspace, free: text.len(), buf: text, end: argv };
    let mut pos = argv;
    let mut kept = Args::new();
    let mut is_whole = true;
    load_own();
    for start in (0..args.len()).step_by(PAIRS_AT_ONCE) {
        let pairs = &mut pairs[..PAIRS_AT_ONCE.min(args.len() - start) * PAIR_LEN];
        args.read_pairs(start, pairs)?;
        for (i, pair) in (start..).zip(pairs.as_chunks_mut::<PAIR_LEN>().0) {
            let arg = args.get(i, pair);
            let len = arg.len();
            pos = pos.checked_sub(len).filter(|&pos| pos >= bottom).ok_or(ERR_MANYARGS)?;
            is_whole = is_whole && (i == 0 || kept.push(b" "));
            if is_whole {
                let mut head = [0; ARGS_LEN + 1];
                let head = &mut head[..len.min(ARGS_LEN + 1)];
                arg.read(0, head)?;
                is_whole = kept.push(head);
            }
            text.put(arg)?;
            pair[..PAIR_LEN / 2].copy_from_slice(&pos.to_le_bytes());
            pair[PAIR_LEN / 2..].copy_from_slice(&len.to_le_bytes());
        }
        copy_to(aspace, argv + start * PAIR_LEN, pairs)?;
    }
    text.flush()?;
    Ok(Placed { sp: pos & !0xf, argv, args: kept })
}

/// The bytes of arguments on their way to a new stack, which is filled downwards: those in `buf`
/// from `free` on go right below the address `end`.
struct Text<'a> {
    aspace: AddrSpace,
    buf: &'a mut [u8],
    free: usize,
    end: usize,
}

impl Text<'_> {
    /// Add `arg` below what there is, from its last bytes to its first.
    fn put(&mut self, arg: Argument) -> crate::Result<()> {
        let mut left = arg.len();
        while left > 0 {
            if self.free == 0 {
                self.flush()?;
            }
            let len = left.min(self.free);
            left -= len;
            arg.read(left, &mut self.buf[self.free - len..self.free])?;
            self.free -= len;
        }
        Ok(())
    }

    fn flush(&mut self) -> crate::Result<()> {
        let bytes = &self.buf[self.free..];
        self.end -= bytes.len();
        self.free = self.buf.len();
        copy_to(self.aspace, self.end, bytes)
    }
}

/// Copy `bytes` to the address `at` of the new space `aspace`, and load the caller's again.
fn copy_to(aspace: AddrSpace, at: usize, bytes: &[u8]) -> crate::Result<()> {
    let is_copied = bytes.is_empty() || aspace_copy_in(aspace, at, bytes);
    load_own();
    if is_copied { Ok(()) } else { Err("load: cannot copy the arguments") }
}

/// Load the running process's own space, for a copy from it or the way back to it.  A kernel
/// process has none, so for one this does nothing.
fn load_own() {
    if let Some(own) = current_aspace() {
        aspace_switch(own);
    }
}

/// Give the running process a new image, as an exec does: the process keeps its
/// identity, its descriptors and its parent, but takes `loaded`'s address space,
/// text, file, segments and arguments, the name `name` and the program `path`, whose file held
/// `edition` before it was read, and has no note handler and no registers yet.  The address
/// space the process ran before comes back, with its text, its file and what is attached there, for
/// [`free_replaced`], and the caller must
/// switch the machine to `loaded.aspace` before it enters the new image, since until
/// then the machine still translates user addresses through the space the process ran
/// before.  Panics when no process runs.
pub fn replace_image(
    loaded: Loaded,
    name: &[u8],
    path: &[u8],
    edition: Option<Edition>,
) -> Replaced {
    let me = up().expect("replace_image: no process to replace");
    with_table(|table| {
        let idx = table.slot_of(me).expect("replace_image: process has no slot");
        let proc = &mut table.procs[idx];
        let old = proc
            .aspace
            .replace(loaded.aspace)
            .expect("replace_image: process has no address space");
        proc.segments = loaded.segments;
        proc.has_registers = false;
        let len = name.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&name[..len]);
        proc.args = loaded.args;
        proc.is_closed = false;
        proc.program.set(path, edition);
        if let Some(notes) = &mut proc.notes {
            notes.forget_handler();
        }
        let text = core::mem::replace(&mut proc.text, loaded.text);
        let file = core::mem::replace(&mut proc.file, loaded.file);
        Replaced::new(old, core::mem::take(&mut proc.attached), text, file)
    })
}

/// Read the ELF header of `image` and then the program header table, wherever
/// in the file it is, into `buf`, and parse them.  The table is no longer than
/// `buf`, which holds [`IOUNIT`] bytes.
fn read_headers(image: &dyn Image, buf: &mut [u8]) -> crate::Result<Executable> {
    read_full(image, 0, &mut buf[..HEADER_LEN])?;
    let header = Header::parse(&buf[..HEADER_LEN], MACHINE)?;
    let table = &mut buf[..header.table_len()];
    read_full(image, header.table_offset(), table)?;
    Executable::parse(&header, table)
}

/// The kind of segment `load` becomes: text when it executes, and data
/// otherwise.
fn kind_of(load: &Load) -> Kind {
    if is_text(&load) { Kind::Text } else { Kind::Data }
}

/// Put the segments of a parsed image into `segments`, in whole pages: one for each `PT_LOAD`; the
/// empty segment that a `brk` moves, at the top of the highest data segment,
/// which is the `end` symbol of the image's linker script; and the stack.  An
/// image with no data segment gets no room for `brk`.  Fails when a load does not
/// start at a page, reaches the stack, or leaves no slot for the others.
fn lay_out(exec: &Executable, segments: &mut Segments) -> crate::Result<()> {
    let mut data_top = None;
    for load in exec.loads() {
        let top = load.vaddr + load.mem_size;
        if !load.vaddr.is_multiple_of(PAGE_SIZE_4K) {
            return Err("load: a segment does not start at a page");
        }
        if top > STACK.base {
            return Err("load: a segment overlaps the stack");
        }
        let (kind, top) = (kind_of(load), top.next_multiple_of(PAGE_SIZE_4K));
        if kind == Kind::Data {
            data_top = data_top.max(Some(top));
        }
        push(segments, kind, load.vaddr, top)?;
    }
    if let Some(top) = data_top {
        push(segments, Kind::Bss, top, top)?;
    }
    push(segments, STACK.kind, STACK.base, STACK.top)
}

/// Add the segment `[base, top)` of `kind` to `segments`.
fn push(segments: &mut Segments, kind: Kind, base: usize, top: usize) -> crate::Result<()> {
    if segments.len() == MAX_SEGMENTS {
        return Err("load: too many segments beside the stack");
    }
    segments
        .push(Segment::new(kind, base, top, Perms::of(kind)))
        .map_err(|_| "load: the segments overlap")
}

/// Map zeroed pages for `[base, top)`, at most [`MAP_MOST`] bytes at a time, so
/// that interrupts come in between.
fn map_pages(aspace: AddrSpace, base: usize, top: usize, perms: Perms) -> crate::Result<()> {
    for at in (base..top).step_by(MAP_MOST) {
        if !aspace_map(aspace, at, MAP_MOST.min(top - at), perms) {
            return Err(ERR_NOPAGES);
        }
    }
    Ok(())
}

/// Map the pages of `load`, which is data, and read its file bytes from `image` into them, as
/// many at a time as `buf` holds and a read gives.  A read may sleep and other
/// processes run meanwhile, so each piece is in `buf` before `aspace` is touched,
/// and its pages are mapped then and not before.
fn fill_segment(
    aspace: AddrSpace,
    load: &Load,
    image: &dyn Image,
    buf: &mut [u8],
) -> crate::Result<()> {
    let perms = Perms::of(Kind::Data);
    let mut mapped = load.vaddr;
    let mut done = 0;
    while done < load.file_size {
        let most = buf.len().min(load.file_size - done);
        let n = read_some(image, load.offset + done as u64, &mut buf[..most])?;
        let addr = load.vaddr + done;
        let needed = (addr + n).next_multiple_of(PAGE_SIZE_4K);
        map_pages(aspace, mapped, needed, perms)?;
        mapped = needed;
        if !aspace_copy_in(aspace, addr, &buf[..n]) {
            return Err("load: cannot fill the segment");
        }
        done += n;
    }
    let top = (load.vaddr + load.mem_size).next_multiple_of(PAGE_SIZE_4K);
    map_pages(aspace, mapped, top, perms)
}
