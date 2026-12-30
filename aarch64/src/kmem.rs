use core::sync::atomic::{AtomicUsize, Ordering};

use crate::param::KZERO;
use port::mem::{PhysAddr, PhysRange, VirtRange};

/// The offset between the kernel's link-time physical addresses and where it
/// was actually loaded: the real load address minus the link-time one.  Set
/// once by the boot assembly after the BSS is cleared, and read through the
/// whole boot.
static LOAD_OFFSET: AtomicUsize = AtomicUsize::new(0);

/// Record the physical load offset.  Called from the boot assembly after the
/// BSS is cleared and before any code maps or touches the kernel image.
#[unsafe(no_mangle)]
pub extern "C" fn init_load_offset(offset: usize) {
    LOAD_OFFSET.store(offset, Ordering::Relaxed);
}

/// The physical load offset: real physical address equals link-time physical
/// address plus this.
pub fn load_offset() -> usize {
    LOAD_OFFSET.load(Ordering::Relaxed)
}

// These map to definitions in kernel.ld
unsafe extern "C" {
    static boottext_pa: [u64; 0];
    static eboottext_pa: [u64; 0];
    static text_pa: [u64; 0];
    static etext_pa: [u64; 0];
    static rodata_pa: [u64; 0];
    #[cfg(not(test))]
    static names_pa: [u64; 0];
    static erodata_pa: [u64; 0];
    static data_pa: [u64; 0];
    static edata_pa: [u64; 0];
    static bss_pa: [u64; 0];
    static ebss_pa: [u64; 0];
    static earlyvm_pagetables_pa: [u64; 0];
    static eearlyvm_pagetables_pa: [u64; 0];
    static end_pa: [u64; 0];
}

/// Shift a link-time physical range to the real physical addresses, by the
/// physical load offset.
fn shifted(range: PhysRange, offset: usize) -> PhysRange {
    PhysRange::new(
        PhysAddr::new(range.start.addr() + offset as u64),
        PhysAddr::new(range.end.addr() + offset as u64),
    )
}

fn base_physaddr() -> PhysAddr {
    PhysAddr::new(0)
}

fn eboottext_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(eboottext_pa.as_ptr().addr() as u64) }
}

/// The addresses of the boot code, with the constants it loads.
pub fn boot_code() -> VirtRange {
    let code = unsafe { boottext_pa.as_ptr().addr()..eboottext_pa.as_ptr().addr() };
    VirtRange::new(KZERO + code.start, KZERO + code.end)
}

/// The addresses of the code.
#[cfg(not(test))]
pub fn text() -> VirtRange {
    let code = unsafe { text_pa.as_ptr().addr()..etext_pa.as_ptr().addr() };
    VirtRange::new(KZERO + code.start, KZERO + code.end)
}

/// The room for the names of the functions and the lines of their calls, at the start of which
/// `cargo xtask dist` puts them.
#[cfg(not(test))]
pub fn names() -> &'static [u8] {
    let (start, end) = unsafe { (names_pa.as_ptr().addr(), erodata_pa.as_ptr().addr()) };
    let start = core::ptr::with_exposed_provenance(KZERO + start);
    // SAFETY: this is mapped to read, and nothing writes to it.
    unsafe { core::slice::from_raw_parts(start, KZERO + end - start.addr()) }
}

fn text_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(text_pa.as_ptr().addr() as u64) }
}

fn etext_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(etext_pa.as_ptr().addr() as u64) }
}

fn rodata_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(rodata_pa.as_ptr().addr() as u64) }
}

fn erodata_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(erodata_pa.as_ptr().addr() as u64) }
}

fn data_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(data_pa.as_ptr().addr() as u64) }
}

fn edata_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(edata_pa.as_ptr().addr() as u64) }
}

fn bss_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(bss_pa.as_ptr().addr() as u64) }
}

fn ebss_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(ebss_pa.as_ptr().addr() as u64) }
}

fn earlyvm_pagetables_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(earlyvm_pagetables_pa.as_ptr().addr() as u64) }
}

fn eearlyvm_pagetables_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(eearlyvm_pagetables_pa.as_ptr().addr() as u64) }
}

fn end_physaddr() -> PhysAddr {
    unsafe { PhysAddr::new(end_pa.as_ptr().addr() as u64) }
}

/// The kernel image and the device tree are mapped at `KZERO + physical
/// address - load offset`, so on every machine the image keeps its link-time
/// virtual addresses.  These ranges are the real physical addresses: the
/// link-time ones plus the load offset.
pub fn boottext_physrange() -> PhysRange {
    shifted(PhysRange::new(base_physaddr(), eboottext_physaddr()), load_offset())
}

pub fn text_physrange() -> PhysRange {
    shifted(PhysRange::new(text_physaddr(), etext_physaddr()), load_offset())
}

pub fn rodata_physrange() -> PhysRange {
    shifted(PhysRange::new(rodata_physaddr(), erodata_physaddr()), load_offset())
}

pub fn data_physrange() -> PhysRange {
    shifted(PhysRange::new(data_physaddr(), edata_physaddr()), load_offset())
}

/// .data, .bss, the early page tables and padding up to the 2MiB-aligned end.
pub fn rwdata_physrange() -> PhysRange {
    shifted(PhysRange::new(data_physaddr(), end_physaddr()), load_offset())
}

pub fn bss_physrange() -> PhysRange {
    shifted(PhysRange::new(bss_physaddr(), ebss_physaddr()), load_offset())
}

pub fn earlyvm_pages_physrange() -> PhysRange {
    shifted(
        PhysRange::new(earlyvm_pagetables_physaddr(), eearlyvm_pagetables_physaddr()),
        load_offset(),
    )
}

pub fn total_kernel_physrange() -> PhysRange {
    shifted(PhysRange::new(base_physaddr(), end_physaddr()), load_offset())
}

/// Transform the physical address to a virtual address, under the mapping rule
/// the kernel image uses: KZERO plus the physical address minus the load
/// offset.
pub fn physaddr_as_ptr_mut_offset_from_kzero<T>(pa: PhysAddr) -> *mut T {
    (pa.addr() as usize).wrapping_sub(load_offset()).wrapping_add(KZERO) as *mut T
}

/// Given a virtual address, return the physical address.  Makes a massive assumption
/// that the code is mapped offset to KZERO, so should be used with extreme care.
/// TODO: Remove this altogether, otherwise it'll get used when it shouldn't.
fn from_virt_to_physaddr(va: usize) -> PhysAddr {
    debug_assert!(va >= KZERO, "from_virt_to_physaddr: va {va} must be >= KZERO ({KZERO})");
    PhysAddr::new((va - KZERO) as u64 + load_offset() as u64)
}

/// Given an address, return the physical address.  Makes a massive assumption
/// that the code is mapped offset to KZERO, so should be used with extreme care.
pub fn from_ptr_to_physaddr_offset_from_kzero<T>(a: *const T) -> PhysAddr {
    from_virt_to_physaddr(a.addr())
}

#[cfg(test)]
mod tests {
    use crate::vm::VaMapping;
    use port::mem::PAGE_SIZE_4K;

    use super::*;

    /// The virt machine loads the kernel at RAM base 0x4000_0000 + 0x80000,
    /// while it was linked to run at physical 0x80000.
    const VIRT_LOAD_OFFSET: usize = 0x4000_0000;

    #[test]
    fn shifted_physrange_adds_offset() {
        let link_time = PhysRange::with_len(0x80000, 0x1000);
        assert_eq!(shifted(link_time, VIRT_LOAD_OFFSET), PhysRange::with_len(0x4008_0000, 0x1000));
    }

    #[test]
    fn shifted_physrange_zero_offset_is_identity() {
        let link_time = PhysRange::with_len(0x80000, 0x1000);
        assert_eq!(shifted(link_time, 0), link_time);
    }

    #[test]
    fn kernel_mapped_at_link_time_vas_with_non_zero_offset() {
        // The image is mapped with VaMapping::Offset(KZERO - load offset),
        // i.e. at KZERO plus the real physical address minus the load offset,
        // which is the link-time virtual address on every machine.
        let va_mapping = VaMapping::Offset(KZERO - VIRT_LOAD_OFFSET);
        let real_text = shifted(PhysRange::with_len(0x80000, 4 * PAGE_SIZE_4K), VIRT_LOAD_OFFSET);
        assert_eq!(va_mapping.map(real_text.start), KZERO + 0x80000);
    }
}
