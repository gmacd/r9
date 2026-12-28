use super::*;
use crate::arch::{
    aspace_copy_in, aspace_fill_text, aspace_free, aspace_make, aspace_map, aspace_switch, splhi,
    splx,
};
use crate::elf::{Executable, HEADER_LEN, Header, Load, MACHINE, PF_X};
use crate::mem::PAGE_SIZE_4K;
use crate::segment::{Kind, Perms, Segment, Segments, USTACK_SIZE, USTKTOP};
use crate::syscall::{IOUNIT, bounce_buffer};

/// The most arguments a process's entry takes: the `exec` call's limit,
/// and the most the argument array placed at the top of a new stack holds.
pub const MAX_ARGS: usize = 64;

/// The error string for a file that ends before what its headers name.
pub const ERR_CUT_SHORT: &str = "load: the file ends early";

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
/// how much.  The end of the file is an error: only bytes the headers name are
/// asked for.
fn read_some(image: &dyn Image, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    match image.read_at(offset, buf)? {
        0 => Err(ERR_CUT_SHORT),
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
/// read and found good.  On any failure the one built so far is discarded with
/// [`discard_aspace`] and the error returned.
pub fn load_image(image: &dyn Image, args: &[&[u8]]) -> crate::Result<Loaded> {
    let mut buf = bounce_buffer(IOUNIT)?;
    let exec = read_headers(image, &mut buf)?;
    let aspace = aspace_make().ok_or("load: cannot make the address space")?;

    let stack = Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, Perms::of(Kind::Stack));
    let result = build_address_space(aspace, &exec, image, &mut buf).and_then(|mut segments| {
        push_bss(&mut segments)?;
        segments.push(stack).map_err(|_| "load: no segment slot left for the stack")?;
        if !aspace_map(aspace, stack.base, stack.size(), stack.perms) {
            return Err("load: cannot map the stack");
        }
        Ok(segments)
    });

    let segments = match result {
        Ok(segments) => segments,
        Err(err) => {
            discard_aspace(aspace);
            return Err(err);
        }
    };

    let (sp, argc, argv) = match place_args(aspace, stack, args) {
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

/// Place `args` at the top of the new stack: each argument's bytes copied
/// down from the stack top, then the array of (pointer, length) pairs
/// below them, 16-byte aligned, and return the stack pointer — the array's
/// address, 16-byte aligned — with the argument count and the array
/// address.  An image with no arguments enters at the stack top, masked to
/// a whole number of 16, which the stack top already is, with a count of
/// zero.  The placement stays inside the stack segment, and one that would
/// run off its bottom fails.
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

    let mut pos = stack.top;
    let mut ptrs = [0usize; MAX_ARGS];
    for (i, arg) in args.iter().enumerate() {
        pos = pos
            .checked_sub(arg.len())
            .filter(|&pos| pos >= stack.base)
            .ok_or("load: the arguments do not fit the stack")?;
        if !arg.is_empty() && !aspace_copy_in(aspace, pos, arg) {
            return Err("load: cannot copy the arguments");
        }
        ptrs[i] = pos;
    }

    let arr = pos
        .checked_sub(args.len() * 2 * core::mem::size_of::<u64>())
        .map(|arr| arr & !0xf)
        .filter(|&arr| arr >= stack.base)
        .ok_or("load: the arguments do not fit the stack")?;

    let mut pairs = [0u8; MAX_ARGS * 2 * core::mem::size_of::<u64>()];
    for (i, arg) in args.iter().enumerate() {
        let pair = &mut pairs[i * 2 * core::mem::size_of::<u64>()..];
        pair[..core::mem::size_of::<u64>()].copy_from_slice(&ptrs[i].to_le_bytes());
        pair[core::mem::size_of::<u64>()..2 * core::mem::size_of::<u64>()]
            .copy_from_slice(&(arg.len() as u64).to_le_bytes());
    }
    if !aspace_copy_in(aspace, arr, &pairs[..args.len() * 2 * core::mem::size_of::<u64>()]) {
        return Err("load: cannot copy the argument array");
    }

    Ok((arr, args.len(), arr))
}

/// Give the running process a new image, as an exec does: the process keeps
/// its identity, its descriptors and its parent, but takes `loaded`'s
/// address space, segments and arguments and the name `name`.  The address space the
/// process ran before comes back for the caller to free, and the caller must
/// switch the machine to `loaded.aspace` before it enters the new image,
/// since until then the machine still translates user addresses through the
/// space the process ran before.  Panics when no process runs.
pub fn replace_image(loaded: Loaded, name: &[u8]) -> AddrSpace {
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
        old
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

/// Build the address space of a parsed image: map one segment per `PT_LOAD`
/// and fill it from `image` through `buf`, and return the segments built.  The
/// caller frees the address space on any error.
fn build_address_space(
    aspace: AddrSpace,
    exec: &Executable,
    image: &dyn Image,
    buf: &mut [u8],
) -> crate::Result<Segments> {
    let mut segments = Segments::new();
    for load in exec.loads() {
        let kind = if load.flags & PF_X != 0 { Kind::Text } else { Kind::Data };
        let perms = Perms::of(kind);
        let len = load.mem_size.next_multiple_of(PAGE_SIZE_4K);
        if !aspace_map(aspace, load.vaddr, len, perms) {
            return Err("load: cannot map the segment");
        }
        fill_segment(aspace, load, kind, image, buf)?;
        segments
            .push(Segment::new(kind, load.vaddr, load.vaddr + len, perms))
            .map_err(|_| "load: the segments do not fit")?;
    }
    Ok(segments)
}

/// Read the file bytes of `load` from `image` into its mapped pages, as many at
/// a time as `buf` holds and a read gives.  A read may sleep and other processes
/// run meanwhile, so each piece is in `buf` before `aspace` is touched.
fn fill_segment(
    aspace: AddrSpace,
    load: &Load,
    kind: Kind,
    image: &dyn Image,
    buf: &mut [u8],
) -> crate::Result<()> {
    let mut done = 0;
    while done < load.file_size {
        let most = buf.len().min(load.file_size - done);
        let n = read_some(image, load.offset + done as u64, &mut buf[..most])?;
        let addr = load.vaddr + done;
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
    Ok(())
}

/// Push the empty data segment — the room a `brk` moves — at the top of
/// the highest data segment: every data segment's top is rounded to a
/// whole number of pages, so the segment starts empty there, at the `end`
/// symbol of the image's linker script, and grows up from it.  An image
/// with no data segment gets none: `brk` has no room to move.
fn push_bss(segments: &mut Segments) -> crate::Result<()> {
    let Some(data_top) =
        segments.iter().filter(|seg| seg.kind == Kind::Data).map(|seg| seg.top).max()
    else {
        return Ok(());
    };
    segments
        .push(Segment::new(Kind::Bss, data_top, data_top, Perms::of(Kind::Bss)))
        .map_err(|_| "load: no segment slot left for the data segment")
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
