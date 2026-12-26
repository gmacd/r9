//! The parser for static ELF64 executables: a view over the image bytes
//! with no allocation, for the loader that makes a user process from an
//! image.
//!
//! The file is checked as it is read: the header must be a 64-bit
//! little-endian executable of the machine the caller gives, every program
//! header must lie in the file, and every `PT_LOAD` must name file bytes
//! the file holds and a memory range inside the user address range, below
//! [`USTKTOP`](crate::segment::USTKTOP).  A file that fails any check is an
//! error, never a panic: nothing in the parser indexes or slices without a
//! check first.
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

use crate::segment::{MAX_SEGMENTS, USTKTOP};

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
const HEADER_LEN: usize = 64;

/// The length of one ELF64 program header entry.
const PHENT_LEN: usize = 56;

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
/// bytes that fill it, the size of the memory range, and its flag bits.
/// The memory range may be larger than the file bytes: the tail past them
/// is zeroed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Load<'a> {
    /// The first user address of the range.
    pub vaddr: usize,
    /// The file bytes that fill the range from its start.
    pub bytes: &'a [u8],
    /// The size of the memory range, in bytes.
    pub mem_size: usize,
    /// The segment's flag bits, the `PF_` bits of its program header.
    pub flags: u32,
}

/// A parsed static ELF64 executable: the entry address and the `PT_LOAD`
/// segments, every offset and size of which was checked against the image
/// bytes.  The image outlives the parse: the loads borrow its bytes.
#[derive(Clone, Copy)]
pub struct Executable<'a> {
    entry: usize,
    loads: [Load<'a>; MAX_SEGMENTS],
    nloads: usize,
}

impl<'a> Executable<'a> {
    /// Parse the static ELF64 little-endian executable in `bytes`, whose
    /// machine number the caller gives: the header is checked for the 64-bit
    /// class, the little-endian encoding, the executable type and the
    /// machine, then every program header for its place in the file, then
    /// every `PT_LOAD` for its file bytes, its memory range inside the user
    /// address range, and its permissions.  A file that fails any check is
    /// an error, never a panic.
    pub fn parse(bytes: &'a [u8], machine: u16) -> crate::Result<Executable<'a>> {
        if bytes.len() < HEADER_LEN {
            return Err("elf: file shorter than the header");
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
        let entry = read_u64(bytes, E_ENTRY)? as usize;
        let phoff = read_u64(bytes, E_PHOFF)? as usize;
        let phentsize = read_u16(bytes, E_PHENTSIZE)?;
        let phnum = read_u16(bytes, E_PHNUM)? as usize;

        if phentsize as usize != PHENT_LEN {
            return Err("elf: program header entry size");
        }
        let table_len = phnum.checked_mul(PHENT_LEN).ok_or("elf: program headers wrap")?;
        let table_end = phoff.checked_add(table_len).ok_or("elf: program headers wrap")?;
        if table_end > bytes.len() {
            return Err("elf: program headers past the end");
        }

        let mut image =
            Executable { entry, loads: [const { Load::empty() }; MAX_SEGMENTS], nloads: 0 };
        for i in 0..phnum {
            let ph = phoff + i * PHENT_LEN;
            let p_type = read_u32(bytes, ph)?;
            if p_type != PT_LOAD {
                continue;
            }
            let flags = read_u32(bytes, ph + 4)?;
            let offset = read_u64(bytes, ph + 8)? as usize;
            let vaddr = read_u64(bytes, ph + 16)? as usize;
            let filesz = read_u64(bytes, ph + 32)? as usize;
            let memsz = read_u64(bytes, ph + 40)? as usize;

            if flags & PF_W != 0 && flags & PF_X != 0 {
                return Err("elf: segment writes and executes");
            }
            if filesz > memsz {
                return Err("elf: segment file size exceeds memory size");
            }
            let mem_end = vaddr.checked_add(memsz).ok_or("elf: segment range wraps")?;
            if mem_end > USTKTOP {
                return Err("elf: segment outside the user range");
            }
            let file_end = offset.checked_add(filesz).ok_or("elf: segment file range wraps")?;
            if file_end > bytes.len() {
                return Err("elf: segment past the end of the file");
            }
            let load = Load { vaddr, bytes: &bytes[offset..file_end], mem_size: memsz, flags };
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
        Ok(image)
    }

    /// The address the image enters at.
    pub fn entry(&self) -> usize {
        self.entry
    }

    /// The number of `PT_LOAD` segments the image holds.
    pub fn nloads(&self) -> usize {
        self.nloads
    }

    /// The `i`th `PT_LOAD` segment, in the order the program headers hold
    /// them, or `None` when `i` is past the last.
    pub fn load(&self, i: usize) -> Option<Load<'a>> {
        if i < self.nloads { Some(self.loads[i]) } else { None }
    }
}

impl Load<'_> {
    /// An empty load, the value every slot of a fresh image holds.
    const fn empty() -> Load<'static> {
        Load { vaddr: 0, bytes: &[], mem_size: 0, flags: 0 }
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

    /// The length of one program header entry.
    const PHENT: usize = 56;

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
        let ph = fixture_phoff() + i * PHENT;
        bytes[ph + off..ph + off + 8].copy_from_slice(&value.to_le_bytes());
    }

    /// The fixture is the built `init` image: it parses as an aarch64
    /// executable, enters at its `_start`, and holds the two `PT_LOAD`
    /// segments its linker script makes: the read-execute text at zero and
    /// the read-only data above it, each a page of file bytes filling a page
    /// of memory.
    #[test]
    fn fixture_parses() {
        let image = Executable::parse(INIT_ELF, INIT_MACHINE).expect("the fixture parses");

        assert_eq!(image.entry(), 0xb0);
        assert_eq!(image.nloads(), 2);

        let text = image.load(0).expect("the text load");
        assert_eq!(text.vaddr, 0);
        assert_eq!(text.mem_size, 0x1000);
        assert_eq!(text.bytes.len(), 0x1000);
        assert_eq!(text.flags, PF_R | PF_X);

        let rodata = image.load(1).expect("the rodata load");
        assert_eq!(rodata.vaddr, 0x1000);
        assert_eq!(rodata.mem_size, 0x1000);
        assert_eq!(rodata.bytes.len(), 0x1000);
        assert_eq!(rodata.flags, PF_R);

        assert_eq!(image.load(2), None);
    }

    /// An image whose machine number is not the one the caller gives is
    /// refused, as is one of any other type or encoding the header does not
    /// name: a 32-bit class, a big-endian file, and a shared object.
    #[test]
    fn header_checks() {
        assert!(Executable::parse(INIT_ELF, 62).is_err());

        let wrong_class = corrupt(EI_CLASS, 1, 1);
        assert!(Executable::parse(&wrong_class, INIT_MACHINE).is_err());

        let wrong_endianness = corrupt(EI_DATA, 2, 1);
        assert!(Executable::parse(&wrong_endianness, INIT_MACHINE).is_err());

        let shared = corrupt(E_TYPE, 3, 2);
        assert!(Executable::parse(&shared, INIT_MACHINE).is_err());
    }

    /// A file shorter than the header, and one whose program header table
    /// runs past its end, are refused.
    #[test]
    fn truncated_file() {
        assert!(Executable::parse(&INIT_ELF[..HEADER_LEN - 1], INIT_MACHINE).is_err());
        assert!(Executable::parse(&INIT_ELF[..fixture_phoff() + PHENT], INIT_MACHINE).is_err());
    }

    /// A segment whose file bytes run past the end of the file, or whose
    /// file range wraps the address space, is refused.
    #[test]
    fn segment_past_the_end() {
        let past = corrupt_phdr(1, P_OFFSET, 0x3000);
        assert!(Executable::parse(&past, INIT_MACHINE).is_err());

        let wrapped = corrupt_phdr(1, P_OFFSET, u64::MAX);
        assert!(Executable::parse(&wrapped, INIT_MACHINE).is_err());
    }

    /// Two segments whose memory ranges share an address are refused,
    /// whether one runs into the other or one holds the other whole.
    #[test]
    fn overlapping_segments() {
        let into = corrupt_phdr(1, P_VADDR, 0x800);
        assert!(Executable::parse(&into, INIT_MACHINE).is_err());

        let holds = corrupt_phdr(0, P_MEMSZ, 0x2000);
        assert!(Executable::parse(&holds, INIT_MACHINE).is_err());
    }

    /// A segment whose memory size exceeds its file bytes parses with the
    /// file bytes as the head of its range and the tail past them left to
    /// the loader to zero: the bss of a data segment.  The second load is
    /// moved above the first's memory size so the two do not overlap.
    #[test]
    fn memory_size_past_the_file_bytes() {
        let mut bytes = INIT_ELF.to_vec();
        write_phdr(&mut bytes, 1, P_VADDR, 0x1800);
        write_phdr(&mut bytes, 0, P_MEMSZ, 0x1800);

        let image = Executable::parse(&bytes, INIT_MACHINE).expect("the image parses");
        let text = image.load(0).expect("the first load");
        assert_eq!(text.mem_size, 0x1800);
        assert_eq!(text.bytes.len(), 0x1000);
    }

    /// A segment whose memory range reaches past the top of the user
    /// address range, or wraps the address space, is refused.
    #[test]
    fn segment_outside_the_user_range() {
        let past_top = corrupt_phdr(1, P_VADDR, USTKTOP as u64 - 0x800);
        assert!(Executable::parse(&past_top, INIT_MACHINE).is_err());

        let wrapped = corrupt_phdr(1, P_VADDR, u64::MAX);
        assert!(Executable::parse(&wrapped, INIT_MACHINE).is_err());
    }

    /// A segment that asks to write and execute together is refused, as is
    /// one whose file bytes exceed its memory size.
    #[test]
    fn write_and_execute_together() {
        let both = corrupt_phdr(0, P_FLAGS, (PF_W | PF_X) as u64);
        assert!(Executable::parse(&both, INIT_MACHINE).is_err());

        let big_file = corrupt_phdr(0, P_FILESZ, 0x2000);
        assert!(Executable::parse(&big_file, INIT_MACHINE).is_err());
    }
}
