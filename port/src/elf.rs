//! The parser for static ELF64 executables: the header and the program
//! headers, with no allocation, for the loader that makes a user process from
//! an image.  It is given those two parts of the file and never the segments'
//! bytes, which the loader reads into place itself.
//!
//! What is parsed is not trusted: the header must be a 64-bit little-endian
//! executable of the machine the caller gives, with at most [`MAX_PHDRS`]
//! program headers, and every `PT_LOAD` must name a file range that does not
//! wrap and a memory range inside the user address range, from
//! [`UZERO`](crate::segment::UZERO) to [`USTKTOP`](crate::segment::USTKTOP),
//! and one that executes must hold the entry address.  A file that fails any
//! check is an error, never a panic.  Whether the file holds the bytes a load names is
//! known only when they are read.
//!
//! A `PT_LOAD` that asks for write and execute together is refused: the
//! segments the loader makes are text, read and execute, or data, read and
//! write, and no segment is both.  The other program header types are not
//! loads and are skipped.
//!
//! The parsed image holds at most [`MAX_SEGMENTS`](crate::segment::MAX_SEGMENTS)
//! loads: the loader makes one segment per load plus the stack, so an image
//! with more loads than the segment set holds cannot be loaded, and parsing
//! it would only build a view nothing can use.

use crate::segment::{MAX_SEGMENTS, USTKTOP, UZERO};

/// The ELF machine number of the machine the kernel runs on, which the
/// process builder gives the parser to check an image against.
#[cfg(target_arch = "aarch64")]
pub const MACHINE: u16 = 183;

/// The ELF machine number of the machine the kernel runs on, which the
/// process builder gives the parser to check an image against.
#[cfg(target_arch = "x86_64")]
pub const MACHINE: u16 = 62;

/// The ELF machine number of the machine the kernel runs on, which the
/// process builder gives the parser to check an image against.
#[cfg(target_arch = "riscv64")]
pub const MACHINE: u16 = 243;

/// The length of the ELF64 header.
pub const HEADER_LEN: usize = 64;

/// The length of one ELF64 program header entry.
const PHENT_LEN: usize = 56;

/// The most program headers an image has: what one read's worth of the file
/// holds, so that the loader's buffer takes the whole table.
pub const MAX_PHDRS: usize = crate::syscall::IOUNIT / PHENT_LEN;

/// The bytes every ELF file starts with.
const MAGIC: &[u8] = b"\x7fELF";

/// The offset of the class byte in the ELF identification.
const EI_CLASS: usize = 4;

/// The class byte of a 64-bit file.
const ELFCLASS64: u8 = 2;

/// The offset of the endianness byte in the ELF identification.
const EI_DATA: usize = 5;

/// The endianness byte of a little-endian file.
const ELFDATA2LSB: u8 = 1;

/// The offset of the file type in the ELF header.
const E_TYPE: usize = 16;

/// The file type of a static executable.
const ET_EXEC: u16 = 2;

/// The offset of the machine in the ELF header.
const E_MACHINE: usize = 18;

/// The offset of the entry address in the ELF header.
const E_ENTRY: usize = 24;

/// The offset of the program header table's file offset in the ELF header.
const E_PHOFF: usize = 32;

/// The offset of the program header entry size in the ELF header.
const E_PHENTSIZE: usize = 54;

/// The offset of the program header count in the ELF header.
const E_PHNUM: usize = 56;

/// The program header type of a loadable segment.
const PT_LOAD: u32 = 1;

/// The program header flag bit of an executable segment.
pub const PF_X: u32 = 1;

/// The program header flag bit of a writable segment.
pub const PF_W: u32 = 2;

/// The program header flag bit of a readable segment.
pub const PF_R: u32 = 4;

/// One `PT_LOAD` of a parsed image: the memory range it fills, the file
/// range that fills it, and its flag bits.  The memory range may be larger
/// than the file range: the tail past it is zeroed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Load {
    /// The first user address of the range.
    pub vaddr: usize,
    /// The size of the memory range, in bytes.
    pub mem_size: usize,
    /// The offset in the file of the bytes that fill the range from its start.
    /// The offset plus `file_size` does not wrap.
    pub offset: u64,
    /// The number of those bytes, at most `mem_size`.
    pub file_size: usize,
    /// The segment's flag bits, the `PF_` bits of its program header.
    pub flags: u32,
}

/// A checked ELF64 header: the entry address and the place of the program
/// header table in the file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    entry: usize,
    table_offset: u64,
    phnum: usize,
}

impl Header {
    /// Parse the header in `bytes`, the start of a file, which must be of a
    /// static ELF64 little-endian executable for `machine`, with program
    /// headers of the size this parser knows and no more than [`MAX_PHDRS`].
    pub fn parse(bytes: &[u8], machine: u16) -> crate::Result<Header> {
        if bytes.len() < HEADER_LEN {
            return Err("elf: file shorter than the header");
        }
        if !bytes.starts_with(MAGIC) {
            return Err("elf: not an ELF file");
        }
        if bytes[EI_CLASS] != ELFCLASS64 {
            return Err("elf: not a 64-bit file");
        }
        if bytes[EI_DATA] != ELFDATA2LSB {
            return Err("elf: not little-endian");
        }
        if read_u16(bytes, E_TYPE)? != ET_EXEC {
            return Err("elf: not an executable");
        }
        if read_u16(bytes, E_MACHINE)? != machine {
            return Err("elf: machine mismatch");
        }
        if read_u16(bytes, E_PHENTSIZE)? as usize != PHENT_LEN {
            return Err("elf: program header entry size");
        }
        let header = Header {
            entry: read_u64(bytes, E_ENTRY)? as usize,
            table_offset: read_u64(bytes, E_PHOFF)?,
            phnum: read_u16(bytes, E_PHNUM)? as usize,
        };
        if header.phnum > MAX_PHDRS {
            return Err("elf: too many program headers");
        }
        header
            .table_offset
            .checked_add(header.table_len() as u64)
            .ok_or("elf: program headers wrap")?;
        Ok(header)
    }

    /// The offset in the file of the program header table.  The offset plus
    /// [`table_len`](Header::table_len) does not wrap.
    pub fn table_offset(&self) -> u64 {
        self.table_offset
    }

    /// The length of the program header table in bytes, at most
    /// [`IOUNIT`](crate::syscall::IOUNIT).
    pub fn table_len(&self) -> usize {
        self.phnum * PHENT_LEN
    }
}

/// A parsed static ELF64 executable: the entry address and the `PT_LOAD`
/// segments, every offset and size of which was checked.
#[derive(Clone, Copy)]
pub struct Executable {
    entry: usize,
    loads: [Load; MAX_SEGMENTS],
    nloads: usize,
}

impl Executable {
    /// Parse `table`, the program header table that `header` names: every
    /// `PT_LOAD` is checked for its file range, its memory range, which must be
    /// inside the user address range and apart from the others, and its
    /// permissions.  The entry address must be in a segment that executes.
    pub fn parse(header: &Header, table: &[u8]) -> crate::Result<Executable> {
        if table.len() < header.table_len() {
            return Err("elf: program headers past the end");
        }

        let mut image = Executable {
            entry: header.entry,
            loads: [const { Load::empty() }; MAX_SEGMENTS],
            nloads: 0,
        };
        for i in 0..header.phnum {
            let ph = i * PHENT_LEN;
            let p_type = read_u32(table, ph)?;
            if p_type != PT_LOAD {
                continue;
            }
            let flags = read_u32(table, ph + 4)?;
            let offset = read_u64(table, ph + 8)?;
            let vaddr = read_u64(table, ph + 16)? as usize;
            let filesz = read_u64(table, ph + 32)? as usize;
            let memsz = read_u64(table, ph + 40)? as usize;

            if flags & PF_W != 0 && flags & PF_X != 0 {
                return Err("elf: segment writes and executes");
            }
            if filesz > memsz {
                return Err("elf: segment file size exceeds memory size");
            }
            let mem_end = vaddr.checked_add(memsz).ok_or("elf: segment range wraps")?;
            if vaddr < UZERO || mem_end > USTKTOP {
                return Err("elf: segment outside the user range");
            }
            offset.checked_add(filesz as u64).ok_or("elf: segment file range wraps")?;
            let load = Load { vaddr, mem_size: memsz, offset, file_size: filesz, flags };
            for held in image.loads[..image.nloads].iter() {
                if held.vaddr < mem_end && vaddr < held.vaddr + held.mem_size {
                    return Err("elf: segments overlap");
                }
            }
            if image.nloads == MAX_SEGMENTS {
                return Err("elf: too many segments");
            }
            image.loads[image.nloads] = load;
            image.nloads += 1;
        }
        let is_entered = |load: &Load| {
            load.flags & PF_X != 0
                && (load.vaddr..load.vaddr + load.mem_size).contains(&image.entry)
        };
        if !image.loads().iter().any(is_entered) {
            return Err("elf: entry outside the text");
        }
        Ok(image)
    }

    /// The address the image enters at.
    pub fn entry(&self) -> usize {
        self.entry
    }

    /// The `PT_LOAD` segments, in the order the program headers hold them.
    pub fn loads(&self) -> &[Load] {
        &self.loads[..self.nloads]
    }
}

impl Load {
    /// An empty load, the value every slot of a fresh image holds.
    const fn empty() -> Load {
        Load { vaddr: 0, mem_size: 0, offset: 0, file_size: 0, flags: 0 }
    }
}

/// The `u16` at `off` in `bytes`, little-endian.  The offset was checked to
/// lie in the file before the read, so the slice never fails.
fn read_u16(bytes: &[u8], off: usize) -> crate::Result<u16> {
    let end = off.checked_add(2).ok_or("elf: field offset wraps")?;
    if end > bytes.len() {
        return Err("elf: field past the end of the file");
    }
    Ok(u16::from_le_bytes([bytes[off], bytes[off + 1]]))
}

/// The `u32` at `off` in `bytes`, little-endian.  The offset was checked to
/// lie in the file before the read, so the slice never fails.
fn read_u32(bytes: &[u8], off: usize) -> crate::Result<u32> {
    let end = off.checked_add(4).ok_or("elf: field offset wraps")?;
    if end > bytes.len() {
        return Err("elf: field past the end of the file");
    }
    let mut buf = [0u8; 4];
    buf.copy_from_slice(&bytes[off..end]);
    Ok(u32::from_le_bytes(buf))
}

/// The `u64` at `off` in `bytes`, little-endian.  The offset was checked to
/// lie in the file before the read, so the slice never fails.
fn read_u64(bytes: &[u8], off: usize) -> crate::Result<u64> {
    let end = off.checked_add(8).ok_or("elf: field offset wraps")?;
    if end > bytes.len() {
        return Err("elf: field past the end of the file");
    }
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&bytes[off..end]);
    Ok(u64::from_le_bytes(buf))
}

#[cfg(test)]
mod tests {
    use super::*;

    static INIT_ELF: &[u8] = include_bytes!("../lib/test/elf/init.elf");

    /// The machine number of the aarch64 image the fixture holds, however
    /// the host runs the tests.
    const INIT_MACHINE: u16 = 183;

    /// The file offset of the program header table of the fixture, read
    /// from the fixture's own header, so a corruption lands in the right
    /// bytes however the fixture is laid out.
    fn fixture_phoff() -> usize {
        read_u64(INIT_ELF, E_PHOFF).expect("the fixture's header names the table") as usize
    }

    /// Parse the headers of the whole file in `bytes`, as the loader does.
    fn parse(bytes: &[u8], machine: u16) -> crate::Result<Executable> {
        let header = Header::parse(bytes, machine)?;
        let start = (header.table_offset() as usize).min(bytes.len());
        let end = start.saturating_add(header.table_len()).min(bytes.len());
        Executable::parse(&header, &bytes[start..end])
    }

    /// The field offsets within a program header entry.
    const P_FLAGS: usize = 4;
    const P_OFFSET: usize = 8;
    const P_VADDR: usize = 16;
    const P_FILESZ: usize = 32;
    const P_MEMSZ: usize = 40;

    /// A corrupted copy of the fixture, with `len` bytes written at `off`
    /// from `value`'s little-endian bytes.
    fn corrupt(off: usize, value: u64, len: usize) -> Vec<u8> {
        let mut bytes = INIT_ELF.to_vec();
        let end = off.checked_add(len).expect("test offset lies in the fixture");
        bytes[off..end].copy_from_slice(&value.to_le_bytes()[..len]);
        bytes
    }

    /// A copy of the fixture with the `i`th program header's field at `off`
    /// set to `value`.
    fn corrupt_phdr(i: usize, off: usize, value: u64) -> Vec<u8> {
        let mut bytes = INIT_ELF.to_vec();
        write_phdr(&mut bytes, i, off, value);
        bytes
    }

    /// Sets the `i`th program header's field at `off` in `bytes` to
    /// `value`.
    fn write_phdr(bytes: &mut [u8], i: usize, off: usize, value: u64) {
        let ph = fixture_phoff() + i * PHENT_LEN;
        bytes[ph + off..ph + off + 8].copy_from_slice(&value.to_le_bytes());
    }

    /// The fixture is the built `init` image: it parses as an aarch64
    /// executable, enters at its `_start`, and holds the two `PT_LOAD`
    /// segments its linker script makes: the read-execute text at [`UZERO`] and
    /// the read-only data above it, each a page of file bytes filling a page
    /// of memory.
    #[test]
    fn fixture_parses() {
        let image = parse(INIT_ELF, INIT_MACHINE).expect("the fixture parses");

        assert_eq!(image.entry(), UZERO + 0xb0);
        assert_eq!(image.loads().len(), 2);

        let text = image.loads()[0];
        assert_eq!(text.vaddr, UZERO);
        assert_eq!(text.mem_size, 0x1000);
        assert_eq!(text.file_size, 0x1000);
        assert_eq!(text.flags, PF_R | PF_X);

        let rodata = image.loads()[1];
        assert_eq!(rodata.vaddr, UZERO + 0x1000);
        assert_eq!(rodata.mem_size, 0x1000);
        assert_eq!(rodata.file_size, 0x1000);
        assert_eq!(rodata.flags, PF_R);
    }

    /// An image whose machine number is not the one the caller gives is
    /// refused, as is one of any other type or encoding the header does not
    /// name: a 32-bit class, a big-endian file, and a shared object.
    #[test]
    fn header_checks() {
        assert!(parse(INIT_ELF, 62).is_err());

        let wrong_magic = corrupt(1, b'e' as u64, 1);
        assert_eq!(parse(&wrong_magic, INIT_MACHINE).err(), Some("elf: not an ELF file"));

        let wrong_class = corrupt(EI_CLASS, 1, 1);
        assert!(parse(&wrong_class, INIT_MACHINE).is_err());

        let wrong_endianness = corrupt(EI_DATA, 2, 1);
        assert!(parse(&wrong_endianness, INIT_MACHINE).is_err());

        let shared = corrupt(E_TYPE, 3, 2);
        assert!(parse(&shared, INIT_MACHINE).is_err());
    }

    /// A file shorter than the header, and one whose program header table
    /// runs past its end, are refused.
    #[test]
    fn truncated_file() {
        assert!(parse(&INIT_ELF[..HEADER_LEN - 1], INIT_MACHINE).is_err());
        assert!(parse(&INIT_ELF[..fixture_phoff() + PHENT_LEN], INIT_MACHINE).is_err());
    }

    /// A header table that wraps, holds more entries than [`MAX_PHDRS`], or
    /// has entries of another size is refused, and one of the most entries is
    /// not longer than one read.
    #[test]
    fn header_table_limits() {
        let refused = |off, value, len, err| {
            let bytes = corrupt(off, value, len);
            assert_eq!(Header::parse(&bytes, INIT_MACHINE), Err(err));
        };
        refused(E_PHOFF, u64::MAX, 8, "elf: program headers wrap");
        refused(E_PHNUM, MAX_PHDRS as u64 + 1, 2, "elf: too many program headers");
        refused(E_PHNUM, u16::MAX as u64, 2, "elf: too many program headers");
        refused(E_PHENTSIZE, 55, 2, "elf: program header entry size");

        let most = corrupt(E_PHNUM, MAX_PHDRS as u64, 2);
        let header = Header::parse(&most, INIT_MACHINE).expect("the header parses");
        assert!(header.table_len() <= crate::syscall::IOUNIT);
    }

    /// More loads than a segment set holds are refused.
    #[test]
    fn too_many_loads() {
        let mut table = [0u8; (MAX_SEGMENTS + 1) * PHENT_LEN];
        for (i, entry) in table.as_chunks_mut::<PHENT_LEN>().0.iter_mut().enumerate() {
            entry[..4].copy_from_slice(&PT_LOAD.to_le_bytes());
            entry[P_FLAGS..P_FLAGS + 4].copy_from_slice(&PF_X.to_le_bytes());
            let vaddr = UZERO as u64 + i as u64 * 0x1000;
            entry[P_VADDR..P_VADDR + 8].copy_from_slice(&vaddr.to_le_bytes());
            entry[P_MEMSZ..P_MEMSZ + 8].copy_from_slice(&0x1000u64.to_le_bytes());
        }
        let header = |phnum| Header { entry: UZERO, table_offset: 0, phnum };
        assert!(Executable::parse(&header(MAX_SEGMENTS), &table).is_ok());
        let refused = Executable::parse(&header(MAX_SEGMENTS + 1), &table).err();
        assert_eq!(refused, Some("elf: too many segments"));
    }

    /// A segment whose file range wraps is refused.
    #[test]
    fn segment_file_range_wraps() {
        let wrapped = corrupt_phdr(1, P_OFFSET, u64::MAX);
        assert!(parse(&wrapped, INIT_MACHINE).is_err());
    }

    /// Two segments whose memory ranges share an address are refused,
    /// whether one runs into the other or one holds the other whole.
    #[test]
    fn overlapping_segments() {
        let into = corrupt_phdr(1, P_VADDR, UZERO as u64 + 0x800);
        assert!(parse(&into, INIT_MACHINE).is_err());

        let holds = corrupt_phdr(0, P_MEMSZ, 0x2000);
        assert!(parse(&holds, INIT_MACHINE).is_err());
    }

    /// A segment whose memory size exceeds its file bytes parses with the
    /// file bytes as the head of its range and the tail past them left to
    /// the loader to zero: the bss of a data segment.  The second load is
    /// moved above the first's memory size so the two do not overlap.
    #[test]
    fn memory_size_past_the_file_bytes() {
        let mut bytes = INIT_ELF.to_vec();
        write_phdr(&mut bytes, 1, P_VADDR, UZERO as u64 + 0x1800);
        write_phdr(&mut bytes, 0, P_MEMSZ, 0x1800);

        let image = parse(&bytes, INIT_MACHINE).expect("the image parses");
        let text = image.loads()[0];
        assert_eq!(text.mem_size, 0x1800);
        assert_eq!(text.file_size, 0x1000);
    }

    /// A segment whose memory range reaches past the top of the user
    /// address range, or wraps the address space, is refused.
    #[test]
    fn segment_outside_the_user_range() {
        let past_top = corrupt_phdr(1, P_VADDR, USTKTOP as u64 - 0x800);
        assert!(parse(&past_top, INIT_MACHINE).is_err());

        let wrapped = corrupt_phdr(1, P_VADDR, u64::MAX);
        assert!(parse(&wrapped, INIT_MACHINE).is_err());

        for below in [0, UZERO as u64 - 0x1000, UZERO as u64 - 1] {
            let below = corrupt_phdr(1, P_VADDR, below);
            let refused = parse(&below, INIT_MACHINE).err();
            assert_eq!(refused, Some("elf: segment outside the user range"));
        }
    }

    /// An entry that no executable segment holds is refused, at the ends of the
    /// text as well as in the data.
    #[test]
    fn entry_outside_the_text() {
        let enter = |entry: usize| {
            parse(&corrupt(E_ENTRY, entry as u64, 8), INIT_MACHINE).map(|image| image.entry())
        };
        for good in [UZERO, UZERO + 0xfff] {
            assert_eq!(enter(good), Ok(good));
        }
        for bad in [0, UZERO - 1, UZERO + 0x1000, UZERO + 0x1800, usize::MAX] {
            assert_eq!(enter(bad), Err("elf: entry outside the text"));
        }
    }

    /// A segment that asks to write and execute together is refused, as is
    /// one whose file bytes exceed its memory size.
    #[test]
    fn write_and_execute_together() {
        let both = corrupt_phdr(0, P_FLAGS, (PF_W | PF_X) as u64);
        assert!(parse(&both, INIT_MACHINE).is_err());

        let big_file = corrupt_phdr(0, P_FILESZ, 0x2000);
        assert!(parse(&big_file, INIT_MACHINE).is_err());
    }
}
