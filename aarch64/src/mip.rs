//! The BCM2712's MIP, which turns the messages of the devices below a PCIe root
//! complex into GIC interrupts.  A device writes the number of one of the MIP's
//! interrupts to the MIP's message address, and the MIP raises a GIC interrupt.
//!
//! Broadcom publishes no manual.  The registers are described in
//! `spike/hardware/bcm2712-pcie.md`.

use port::Result;
use port::fdt::{DeviceTree, Node};
use port::mem::PhysRange;

use crate::deviceutil::Registers;
use crate::gic;

const COMPATIBLE: &str = "brcm,bcm2712-mip";

/// One bit to an interrupt, in two words: 31:0 here, and 63:32 at [`HIGH_WORD`]
/// further on.
///
/// Set for an interrupt that is an edge.
const EDGE: usize = 0x20;

/// Set for an interrupt kept from the GIC.
const HOST_MASK: usize = 0x40;

/// Set for an interrupt kept from the firmware's processor.
const FIRMWARE_MASK: usize = 0x60;

/// Set for an interrupt that has been raised for the GIC.
const HOST_STATUS: usize = 0x80;

const HIGH_WORD: usize = 0x10;

/// The interrupts that two words hold.
const MAX_INTERRUPTS: usize = 64;

/// The cells of `msi-ranges`: the GIC, then an interrupt as in the GIC's
/// `interrupts`, whose type and flags have to be these, and the count.
const SHARED_INTERRUPT: u32 = 0;
const RISING_EDGE: u32 = 1;

/// What the device tree says about a MIP.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Description {
    pub registers: PhysRange,

    /// The PCI address that devices write to.
    pub address: u64,

    /// The GIC interrupt that interrupt 0 raises.  The rest follow it.
    first_intid: usize,
    count: usize,
}

impl Description {
    /// The MIP that takes the messages of the root complex at `rc`.
    pub fn new(dt: &DeviceTree, rc: Node) -> Result<Self> {
        let first_cell = |node: &Node, name| {
            dt.property(node, name).and_then(|prop| dt.property_value_as_u32(&prop))
        };
        let node = first_cell(&rc, "msi-parent")
            .and_then(|phandle| dt.node_by_phandle(phandle))
            .filter(|node| dt.node_is_compatible(node, COMPATIBLE))
            .ok_or("the root complex has no mip in the tree")?;
        if first_cell(&node, "brcm,msi-offset").unwrap_or(0) != 0 {
            return Err("the mip's interrupts don't start at 0");
        }

        let registers = dt.node_reg(node, 0).ok_or("the mip has no registers in the tree")?;
        if registers.size() < HOST_STATUS + HIGH_WORD + 4 {
            return Err("the mip has too few registers in the tree");
        }
        let address =
            dt.property_reg_iter(node).nth(1).ok_or("the mip has no message address")?.addr;

        let ranges = dt.property(&node, "msi-ranges").ok_or("the mip has no msi-ranges")?;
        let mut cells = dt.property_value_as_u32_iter(&ranges);
        let mut cell = || cells.next().ok_or("the mip's msi-ranges is too short");
        let gic = dt.node_by_phandle(cell()?);
        if gic.is_none() || gic != gic::find_gic(dt) {
            return Err("the mip's interrupts don't go to the gic");
        }
        let (kind, spi, flags, count) = (cell()?, cell()?, cell()?, cell()?);
        if (kind, flags) != (SHARED_INTERRUPT, RISING_EDGE) {
            return Err("the mip's interrupts aren't shared edges");
        }
        let count = (count as usize).min(MAX_INTERRUPTS);
        Ok(Self { registers, address, first_intid: gic::FIRST_SPI + spi as usize, count })
    }

    /// The GIC interrupt that interrupt `n` raises.
    pub fn intid(&self, n: usize) -> Result<usize> {
        if n < self.count { Ok(self.first_intid + n) } else { Err("the mip has no such interrupt") }
    }

    /// The interrupt that raises the GIC interrupt `intid`.
    pub fn interrupt(&self, intid: usize) -> Option<usize> {
        intid.checked_sub(self.first_intid).filter(|n| *n < self.count)
    }
}

/// Where in a register pair the bit for interrupt `n` is.
fn word_and_bit(n: usize) -> (usize, u32) {
    (n / 32 * HIGH_WORD, 1 << (n % 32))
}

/// A MIP, all of whose interrupts are this kernel's.
pub struct Mip<R> {
    regs: R,

    /// What HOST_MASK holds.
    masked: [u32; 2],
}

impl<R: Registers> Mip<R> {
    /// Make every interrupt an edge, and mask them all, for the firmware's
    /// processor for good.  They are masked first, so that a change of the
    /// trigger can't raise one.
    pub fn new(regs: R) -> Self {
        for reg in [HOST_MASK, FIRMWARE_MASK, EDGE] {
            regs.write32(reg, !0);
            regs.write32_and_wait(reg + HIGH_WORD, !0);
        }
        Self { regs, masked: [!0; 2] }
    }

    /// Let interrupt `n` through to the GIC.
    pub fn unmask(&mut self, n: usize) {
        let (word, bit) = word_and_bit(n);
        self.masked[n / 32] &= !bit;
        self.regs.write32_and_wait(HOST_MASK + word, self.masked[n / 32]);
    }

    pub fn mask(&mut self, n: usize) {
        let (word, bit) = word_and_bit(n);
        self.masked[n / 32] |= bit;
        self.regs.write32_and_wait(HOST_MASK + word, self.masked[n / 32]);
    }

    /// Whether interrupt `n` has been raised.
    pub fn is_raised(&self, n: usize) -> bool {
        let (word, bit) = word_and_bit(n);
        self.regs.read32(HOST_STATUS + word) & bit != 0
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::pcie;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");

    /// What the stock tree must say of RP1's MIP.
    pub fn expected() -> Description {
        Description {
            registers: PhysRange::with_end(0x10_0013_0000, 0x10_0013_00c0),
            address: 0xff_ffff_f000,
            first_intid: 160,
            count: 64,
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_tree_gives_rp1s_mip() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let mip = Description::new(&dt, pcie::find(&dt).unwrap()).unwrap();
        assert_eq!(mip, expected());
        assert_eq!(mip.intid(25), Ok(185));
        assert!(mip.intid(64).is_err());
        assert_eq!(mip.interrupt(185), Some(25));
        assert_eq!(mip.interrupt(159), None);
        assert_eq!(mip.interrupt(224), None);
    }

    /// The other root complexes in the tree have a MIP whose offset isn't 0, or
    /// take messages themselves.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_mip_that_works_otherwise_is_refused() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        for path in ["/axi/pcie@1000110000", "/axi/pcie@1000100000", "/axi"] {
            assert!(Description::new(&dt, dt.find_by_path(path).unwrap()).is_err(), "{path}");
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_tree_without_the_properties_is_an_error() {
        for name in ["msi-ranges\0", "msi-parent\0", "brcm,bcm2712-mip\0"] {
            let mut dtb = PI500_DTB.to_vec();
            for at in 0..dtb.len() - name.len() {
                if dtb[at..].starts_with(name.as_bytes()) {
                    dtb[at] = b'x';
                }
            }
            let dt = DeviceTree::new(&dtb).unwrap();
            assert!(Description::new(&dt, pcie::find(&dt).unwrap()).is_err(), "{name}");
        }
    }

    #[test]
    fn interrupts_have_a_bit_in_two_words() {
        assert_eq!(word_and_bit(25), (0, 1 << 25));
        assert_eq!(word_and_bit(32), (0x10, 1));
        assert_eq!(word_and_bit(63), (0x10, 1 << 31));
    }
}
