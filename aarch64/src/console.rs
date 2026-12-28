//! The console UART, chosen from the device tree.  The early console in
//! `pre_mmu` and the full console in `devcons` both ask [`choose`], so they
//! always run on the same UART.

use port::fdt::{DeviceTree, Node};

/// The Pi's mini UART.
const MINI_UART: &str = "brcm,bcm2835-aux-uart";

/// The Arm PL011 UART: as QEMU's `virt` machine and the Pi's SoC provide it,
/// and as the Pi 5's RP1 chip does.
const PL011: [&str; 2] = ["arm,pl011", "arm,pl011-axi"];

/// Which of the two UARTs the console runs on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    MiniUart,
    Pl011,
}

/// The console's UART, in the order the device tree states it: the first
/// `console=` boot argument that names one of the two UARTs we drive, else the
/// `stdout-path` node if it names one of the two UARTs we drive and is
/// enabled, else the mini UART if the tree has an enabled one, else the
/// first enabled PL011.  Returns the kind and the node the driver is built
/// from.  `None` when the tree has none of them, and the console stays silent.
///
/// The node a boot argument names is used whatever its `status`: firmware can
/// set up a UART without enabling its node.
pub fn choose(dt: &DeviceTree) -> Option<(Kind, Node)> {
    let with_kind = |node| Some((kind(dt, &node)?, node));
    let first_enabled = |wanted| {
        dt.nodes()
            .find(|node| kind(dt, node) == Some(wanted) && dt.node_is_enabled(node))
            .map(|node| (wanted, node))
    };

    dt.boot_args("console")
        .find_map(|name| dt.path_or_alias_node(name).and_then(with_kind))
        .or_else(|| dt.stdout_node().filter(|node| dt.node_is_enabled(node)).and_then(with_kind))
        .or_else(|| first_enabled(Kind::MiniUart))
        .or_else(|| first_enabled(Kind::Pl011))
}

/// Whether the node is behind a PCI root complex, and so can't be reached until
/// the link to it is up.
pub fn is_behind_pci(dt: &DeviceTree, node: &Node) -> bool {
    core::iter::successors(dt.parent(node), |node| dt.parent(node)).any(|node| {
        dt.property(&node, "device_type").and_then(|prop| dt.property_value_bytes(&prop))
            == Some(b"pci\0".as_slice())
    })
}

/// Which of the two UARTs the node is, or `None` if it is neither.
fn kind(dt: &DeviceTree, node: &Node) -> Option<Kind> {
    if dt.node_is_compatible(node, MINI_UART) {
        return Some(Kind::MiniUart);
    }
    PL011.iter().any(|compatible| dt.node_is_compatible(node, compatible)).then_some(Kind::Pl011)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn only_the_header_uart_is_behind_pci() {
        let pi500 = DeviceTree::new(include_bytes!("../lib/bcm2712-rpi-500.dtb")).unwrap();
        let behind = |alias| is_behind_pci(&pi500, &pi500.alias_node(alias).unwrap());
        assert!(behind("uart0"));
        assert!(!behind("serial10"));
    }

    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");
    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static TEST2_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test2.dtb");
    static BCM2712_LIKE_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test4.dtb");
    static TEST5_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test5.dtb");

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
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
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_pi_500_tree_gives_its_pl011() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::Pl011);
        assert_eq!(dt.node_name(&node).unwrap(), "serial@7d001000");
        assert_eq!(dt.node_reg(node, 0).unwrap().start.addr(), 0x10_7d00_1000);
    }

    /// The stock Pi 500 tree with `bootargs` replaced, in the space the
    /// original takes.
    fn pi_500_with_bootargs(bootargs: &str) -> Vec<u8> {
        let stock = DeviceTree::new(PI500_DTB).unwrap().bootargs().unwrap().to_string();
        let start = PI500_DTB.windows(stock.len()).position(|w| w == stock.as_bytes()).unwrap();
        let mut dtb = PI500_DTB.to_vec();
        let padded = format!("{bootargs:<width$}", width = stock.len());
        dtb[start..start + stock.len()].copy_from_slice(padded.as_bytes());
        dtb
    }

    fn chosen_address(dtb: &[u8]) -> u64 {
        let dt = DeviceTree::new(dtb).unwrap();
        let (kind, node) = choose(&dt).unwrap();
        assert_eq!(kind, Kind::Pl011);
        dt.node_reg(node, 0).unwrap().start.addr()
    }

    /// The header UART's node is disabled, and is used because the argument
    /// names it.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_console_argument_chooses_the_header_uart() {
        for bootargs in [
            "console=serial0",
            "console=serial0,115200 console=tty1 root=PARTUUID=1-2 quiet",
            "console=tty1 console=ttyAMA0,115200 console=uart0 console=serial10",
            "console=/axi/pcie@1000120000/rp1/serial@30000,115200",
        ] {
            let dtb = pi_500_with_bootargs(bootargs);
            assert_eq!(chosen_address(&dtb), 0x1f_0003_0000, "{bootargs}");
        }
    }

    /// A name that is no node, or a node that is not a UART we drive, leaves
    /// the choice to `stdout-path`.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_console_argument_that_names_no_uart_is_ignored() {
        for bootargs in ["", "console=", "console=tty1", "console=ethernet0 console=/", "serial0"] {
            let dtb = pi_500_with_bootargs(bootargs);
            assert_eq!(chosen_address(&dtb), 0x10_7d00_1000, "{bootargs}");
        }
    }
}
