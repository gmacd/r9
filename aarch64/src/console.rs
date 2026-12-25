//! The console UART, chosen from the device tree.  The early console in
//! `pre_mmu` and the full console in `devcons` both ask [`choose`], so they
//! always run on the same UART.

use port::fdt::{DeviceTree, Node};

/// The Pi's mini UART.
const MINI_UART: &str = "brcm,bcm2835-aux-uart";

/// The Arm PL011 UART, as QEMU's `virt` machine provides it.
const PL011: &str = "arm,pl011";

/// Which of the two UARTs the console runs on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    MiniUart,
    Pl011,
}

/// The console's UART, in the order the device tree states it: the
/// `stdout-path` node if it names one of the two UARTs we drive and is
/// enabled, else the mini UART if the tree has an enabled one, else the
/// first enabled PL011.  Returns the kind and the node the driver is built
/// from.  `None` when the tree has none of them enabled, and the console
/// stays silent.
pub fn choose(dt: &DeviceTree) -> Option<(Kind, Node)> {
    if let Some(node) = dt.stdout_node().filter(|node| dt.node_is_enabled(node)) {
        if is_compatible(dt, node, MINI_UART) {
            return Some((Kind::MiniUart, node));
        }
        if is_compatible(dt, node, PL011) {
            return Some((Kind::Pl011, node));
        }
    }
    if let Some(node) = dt.find_compatible(MINI_UART).find(|node| dt.node_is_enabled(node)) {
        return Some((Kind::MiniUart, node));
    }
    dt.find_compatible(PL011).find(|node| dt.node_is_enabled(node)).map(|node| (Kind::Pl011, node))
}

fn is_compatible(dt: &DeviceTree, node: Node, compatible: &str) -> bool {
    dt.find_compatible(compatible).any(|n| n == node)
}

#[cfg(test)]
mod tests {
    use super::*;

    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");
    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static TEST2_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test2.dtb");
    static BCM2712_LIKE_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test4.dtb");
    static TEST5_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test5.dtb");

    #[test]
    fn the_pi_falls_back_to_its_mini_uart() {
        let dt = DeviceTree::new(RPI4_DTB).unwrap();
        assert_eq!(dt.stdout_node(), None);
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::MiniUart);
        assert_eq!(dt.node_name(&node).unwrap(), "serial@7e215040");
    }

    #[test]
    fn the_stdout_path_node_wins_over_the_mini_uart() {
        let dt = DeviceTree::new(TEST2_DTB).unwrap();
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::Pl011);
        assert_eq!(dt.node_name(&node).unwrap(), "serial@9000000");
    }

    #[test]
    fn a_bcm2712_tree_gives_the_pl011_above_4g() {
        let dt = DeviceTree::new(BCM2712_LIKE_DTB).unwrap();
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::Pl011);
        assert_eq!(dt.node_reg(node, 0).unwrap().start.addr(), 0x10_7d00_1000);
    }

    /// The stdout node is disabled, so it is skipped and the first
    /// enabled PL011 becomes the console.
    #[test]
    fn a_disabled_stdout_node_is_skipped() {
        let dt = DeviceTree::new(TEST5_DTB).unwrap();
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::Pl011);
        assert_eq!(dt.node_name(&node).unwrap(), "serial@9001000");
    }

    /// The stock Pi 500 tree: the console is the PL011 above 4 GiB that
    /// `stdout-path` names.
    #[test]
    fn the_stock_pi_500_tree_gives_its_pl011() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::Pl011);
        assert_eq!(dt.node_name(&node).unwrap(), "serial@7d001000");
        assert_eq!(dt.node_reg(node, 0).unwrap().start.addr(), 0x10_7d00_1000);
    }
}
