use super::exit::check_interrupted;
use super::*;
use crate::arch::{
    aspace_copy_in, aspace_fill_text, aspace_free, aspace_make, aspace_map, aspace_switch, splhi,
    splx,
};
use crate::elf::{Executable, HEADER_LEN, Header, Load, MACHINE, PF_X};
use crate::mem::PAGE_SIZE_4K;
use crate::segment::{Kind, MAX_SEGMENTS, Perms, Segment, Segments, USTACK_SIZE, USTKTOP};
use crate::syscall::{IOUNIT, bounce_buffer};

/// The most arguments a process's entry takes: the `exec` call's limit,
/// and the most the argument array placed at the top of a new stack holds.
pub const MAX_ARGS: usize = 64;

/// The error string for a file that ends before what its headers name.
pub const ERR_CUT_SHORT: &str = "load: the file ends early";

/// The most bytes a load maps in one call, which zeroes them with interrupts
/// masked: 64 pages.
const MAP_MOST: usize = 64 * PAGE_SIZE_4K;

/// The user stack of every image.
const STACK: Segment =
    Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, Perms::of(Kind::Stack));

/// A user image loaded into a fresh address space: the space itself and
/// the segments it holds, the address the program enters at, the stack
/// pointer it enters with, and the argument count and argument array
/// address its entry takes in x0 and x1, and the arguments as the process
/// keeps them.
pub struct Loaded {
    pub aspace: AddrSpace,
    pub segments: Segments,
    pub entry: usize,
    pub sp: usize,
    pub argc: usize,
    pub argv: usize,
    pub args: Args,
}

/// A file that holds a program, which [`load_image`] reads a piece at a time.
pub trait Image {
    /// Read up to `buf.len()` bytes of the file at `offset` into `buf` and
    /// return the number read, which may be fewer; zero is the end of the
    /// file.  This may sleep.
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize>;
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
fn read_some(image: &dyn Image, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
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
/// stack, read the file bytes in, and place `args` at the top of the new stack as
/// an array of (pointer, length) pairs followed by the bytes themselves,
/// the array below them and the stack pointer 16-byte aligned below both.
/// A segment that executes becomes a text segment, mapped read-execute and
/// never writable, and filled through the text path; every other segment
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
/// [`discard_aspace`] and the error returned.
///
/// A load stops between two reads for whatever would interrupt a sleep, and fails
/// with [`ERR_INTERRUPTED`](crate::dev::ERR_INTERRUPTED).  The exec returns to the
/// old program, which is as it was, and there a process that was killed ends and
/// one with a note takes it.
pub fn load_image(image: &dyn Image, args: &[&[u8]]) -> crate::Result<Loaded> {
    let mut buf = bounce_buffer(IOUNIT)?;
    let parsed = read_headers(image, &mut buf);
    let exec = parsed.as_ref().map_err(|err| *err)?;
    let mut segments = Segments::new();
    lay_out(exec, &mut segments)?;
    let aspace = aspace_make().ok_or("load: cannot make the address space")?;

    let filled = exec
        .loads()
        .iter()
        .try_for_each(|load| fill_segment(aspace, load, image, &mut buf))
        .and_then(|()| map_pages(aspace, STACK.base, STACK.top, STACK.perms));
    let (sp, argc, argv) = match filled.and_then(|()| place_args(aspace, STACK, args)) {
        Ok(placed) => placed,
        Err(err) => {
            discard_aspace(aspace);
            return Err(err);
        }
    };

    Ok(Loaded { aspace, segments, entry: exec.entry(), sp, argc, argv, args: Args::join(args) })
}

/// Free `aspace`, a space built for a call that has failed, and load the
/// running process's own space again.  The free leaves the machine with no
/// user space loaded, and the failed call goes back to user mode without
/// passing through the scheduler, which would load it.  A kernel process has
/// no space to load, so for one this only frees.
pub fn discard_aspace(aspace: AddrSpace) {
    aspace_free(aspace);
    if let Some(own) = current_aspace() {
        aspace_switch(own);
    }
}

/// The bytes of one (pointer, length) pair of the argument array.
const PAIR_LEN: usize = 2 * core::mem::size_of::<u64>();

/// Place `args` at the top of the new stack: each argument's bytes copied
/// down from the stack top, and the array of (pointer, length) pairs
/// below them, 16-byte aligned, and return the stack pointer — the array's
/// address, 16-byte aligned — with the argument count and the array
/// address.  An image with no arguments enters at the stack top, masked to
/// a whole number of 16, which the stack top already is, with a count of
/// zero.  The placement stays inside the stack segment, and one that would
/// run off its bottom fails.  Each pair is copied as it is made, since an
/// array of them all is too much for the kernel's stack.
fn place_args(
    aspace: AddrSpace,
    stack: Segment,
    args: &[&[u8]],
) -> crate::Result<(usize, usize, usize)> {
    if args.is_empty() {
        let sp = stack.top & !0xf;
        return Ok((sp, 0, sp));
    }
    if args.len() > MAX_ARGS {
        return Err("load: too many arguments");
    }

    let arr = args
        .iter()
        .try_fold(stack.top - args.len() * PAIR_LEN, |left, arg| left.checked_sub(arg.len()))
        .map(|arr| arr & !0xf)
        .filter(|&arr| arr >= stack.base)
        .ok_or("load: the arguments do not fit the stack")?;

    let mut pos = stack.top;
    for (i, arg) in args.iter().enumerate() {
        pos -= arg.len();
        if !arg.is_empty() && !aspace_copy_in(aspace, pos, arg) {
            return Err("load: cannot copy the arguments");
        }
        let mut pair = [0u8; PAIR_LEN];
        pair[..PAIR_LEN / 2].copy_from_slice(&pos.to_le_bytes());
        pair[PAIR_LEN / 2..].copy_from_slice(&arg.len().to_le_bytes());
        if !aspace_copy_in(aspace, arr + i * PAIR_LEN, &pair) {
            return Err("load: cannot copy the argument array");
        }
    }

    Ok((arr, args.len(), arr))
}

/// Give the running process a new image, as an exec does: the process keeps its
/// identity, its descriptors and its parent, but takes `loaded`'s address space,
/// segments and arguments and the name `name`, and has no note handler.  The address
/// space the process ran before comes back, with what is attached there, for
/// [`free_replaced`], and the caller must
/// switch the machine to `loaded.aspace` before it enters the new image, since until
/// then the machine still translates user addresses through the space the process ran
/// before.  Panics when no process runs.
pub fn replace_image(loaded: Loaded, name: &[u8]) -> Replaced {
    let me = up().expect("replace_image: no process to replace");
    with_table(|table| {
        let idx = table.slot_of(me).expect("replace_image: process has no slot");
        let proc = &mut table.procs[idx];
        let old = proc
            .aspace
            .replace(loaded.aspace)
            .expect("replace_image: process has no address space");
        proc.segments = loaded.segments;
        let len = name.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&name[..len]);
        proc.args = loaded.args;
        if let Some(notes) = &mut proc.notes {
            notes.forget_handler();
        }
        Replaced::new(old, core::mem::take(&mut proc.attached))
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
    if load.flags & PF_X != 0 { Kind::Text } else { Kind::Data }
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
            return Err("load: out of memory for pages");
        }
    }
    Ok(())
}

/// Map the pages of `load` and read its file bytes from `image` into them, as
/// many at a time as `buf` holds and a read gives.  A read may sleep and other
/// processes run meanwhile, so each piece is in `buf` before `aspace` is touched,
/// and its pages are mapped then and not before.
fn fill_segment(
    aspace: AddrSpace,
    load: &Load,
    image: &dyn Image,
    buf: &mut [u8],
) -> crate::Result<()> {
    let kind = kind_of(load);
    let perms = Perms::of(kind);
    let mut mapped = load.vaddr;
    let mut done = 0;
    while done < load.file_size {
        let most = buf.len().min(load.file_size - done);
        let n = read_some(image, load.offset + done as u64, &mut buf[..most])?;
        let addr = load.vaddr + done;
        let needed = (addr + n).next_multiple_of(PAGE_SIZE_4K);
        map_pages(aspace, mapped, needed, perms)?;
        mapped = needed;
        let filled = if kind == Kind::Text {
            fill_text(aspace, addr, &buf[..n])
        } else {
            aspace_copy_in(aspace, addr, &buf[..n])
        };
        if !filled {
            return Err("load: cannot fill the segment");
        }
        done += n;
    }
    let top = (load.vaddr + load.mem_size).next_multiple_of(PAGE_SIZE_4K);
    map_pages(aspace, mapped, top, perms)
}

/// Write `bytes` into the text pages of the address space from `start` on, one
/// page at a time: the machine's text fill writes no further than the end of
/// the page.  Interrupts are masked across the fills, as the machine's text
/// fill requires: it walks the loaded user table without masking them itself.
fn fill_text(aspace: AddrSpace, start: usize, bytes: &[u8]) -> bool {
    let status = splhi();
    let mut filled = true;
    let mut offset = 0;
    while filled && offset < bytes.len() {
        let addr = start + offset;
        let page_top = (addr | (PAGE_SIZE_4K - 1)) + 1;
        let chunk = (page_top - addr).min(bytes.len() - offset);
        filled = aspace_fill_text(aspace, addr, &bytes[offset..offset + chunk]);
        offset += chunk;
    }
    splx(status);
    filled
}
