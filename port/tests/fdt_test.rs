use port::fdt::{DeviceTree, Range, RangeMapping, RegBlock, TranslatedReg};
use port::mem::PhysRange;

static TEST1_DTB: &[u8] = include_bytes!("../lib/test/fdt/test1.dtb");
static TEST2_DTB: &[u8] = include_bytes!("../lib/test/fdt/test2.dtb");
static TEST3_DTB: &[u8] = include_bytes!("../lib/test/fdt/test3.dtb");
static TEST4_DTB: &[u8] = include_bytes!("../lib/test/fdt/test4.dtb");
static TEST5_DTB: &[u8] = include_bytes!("../lib/test/fdt/test5.dtb");
static TEST6_DTB: &[u8] = include_bytes!("../lib/test/fdt/test6.dtb");
static PI500_DTB: &[u8] = include_bytes!("../../aarch64/lib/bcm2712-rpi-500.dtb");

#[test]
fn find_by_path() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    // Find the first node.  Next token should not be the same node.
    let root = dt.find_by_path("/").unwrap();
    assert_eq!(dt.node_name(&root).unwrap(), "");

    // Misc lookups
    let soc = dt.find_by_path("/soc").unwrap();
    assert_eq!(dt.node_name(&soc).unwrap(), "soc");

    let eth = dt.find_by_path("/reserved-memory/linux,cma").unwrap();
    assert_eq!(dt.node_name(&eth).unwrap(), "linux,cma");

    assert_eq!(dt.find_by_path("/bar"), None);
    assert_eq!(dt.find_by_path("/reserved-memory/foo"), None);
}

#[test]
fn traverse_tree() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let root = dt.root().unwrap();
    assert_eq!(dt.node_name(&root).unwrap(), "");
    assert_eq!(root.depth(), 0);

    let aliases = dt.children(&root).next().unwrap();
    assert_eq!(dt.node_name(&aliases).unwrap(), "aliases");
    assert_eq!(aliases.depth(), 1);

    let soc = dt.children(&root).nth(4).unwrap();
    assert_eq!(dt.node_name(&soc).unwrap(), "soc");
    assert_eq!(soc.depth(), 1);
    let uart = dt.children(&soc).nth(4).unwrap();
    assert_eq!(dt.node_name(&uart).unwrap(), "serial@7e201000");
    assert_eq!(uart.depth(), 2);

    let uart_parent = dt.parent(&uart).unwrap();
    assert_eq!(dt.node_name(&uart_parent).unwrap(), "soc");
    assert_eq!(uart_parent, soc);
}

#[test]
fn find_compatible() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    // Simple test for compatible where there's only a single match in the string list
    let mut dma_iter = dt.find_compatible("shared-dma-pool");
    let dma = dma_iter.next().unwrap();
    assert_eq!(dt.node_name(&dma).unwrap(), "linux,cma");
    assert_eq!(dma.depth(), 2);
    assert!(dma_iter.next().is_none());

    // First, then second matching compatible strings for the same element
    assert_eq!(
        dt.find_compatible("arm,pl011").flat_map(|n| dt.node_name(&n)).collect::<Vec<&str>>(),
        vec!["serial@7e201000"]
    );
    assert_eq!(
        dt.find_compatible("arm,primecell").flat_map(|n| dt.node_name(&n)).collect::<Vec<&str>>(),
        vec!["serial@7e201000"]
    );

    // Find multiple matching nodes
    assert_eq!(
        dt.find_compatible("brcm,bcm2835-sdhci")
            .flat_map(|n| dt.node_name(&n))
            .collect::<Vec<&str>>(),
        vec!["mmc@7e300000", "mmcnr@7e300000"]
    );

    // Doesn't find substrings
    assert!(
        dt.find_compatible("arm").flat_map(|n| dt.node_name(&n)).collect::<Vec<&str>>().is_empty()
    );

    // No match
    assert!(
        dt.find_compatible("xxxx").flat_map(|n| dt.node_name(&n)).collect::<Vec<&str>>().is_empty()
    );
}

#[test]
fn find_compatible_reg() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let uart = dt.find_compatible_reg("arm,pl011", 0).unwrap();
    assert_eq!(uart, PhysRange::with_end(0x3f20_1000, 0x3f20_1000 + 0x200));

    let watchdog = dt.find_compatible_reg("brcm,bcm2835-pm-wdt", 1).unwrap();
    assert_eq!(watchdog, PhysRange::with_end(0x3f00_a000, 0x3f00_a000 + 0x24));

    assert_eq!(dt.find_compatible_reg("arm,pl011", 1), None);

    assert_eq!(dt.find_compatible_reg("xxxx", 0), None);
    assert_eq!(dt.find_compatible_reg("brcm,bcm2837", 0), None);
}

#[test]
fn get_cells() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let node = dt.find_by_path("/reserved-memory").unwrap();
    assert_eq!(
        dt.property(&node, "#address-cells").and_then(|p| dt.property_value_as_u32(&p)),
        Some(1)
    );
    assert_eq!(
        dt.property(&node, "#size-cells").and_then(|p| dt.property_value_as_u32(&p)),
        Some(1)
    );

    let node = dt.find_by_path("/soc/spi@7e204000").unwrap();
    assert_eq!(
        dt.property(&node, "#address-cells").and_then(|p| dt.property_value_as_u32(&p)),
        Some(1)
    );
    assert_eq!(
        dt.property(&node, "#size-cells").and_then(|p| dt.property_value_as_u32(&p)),
        Some(0)
    );
}

#[test]
fn iterate_over_children() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let children = dt
        .find_by_path("/thermal-zones")
        .iter()
        .flat_map(|resmem| dt.children(resmem))
        .flat_map(|n| dt.node_name(&n))
        .collect::<Vec<&str>>();

    assert_eq!(children, vec!["cpu-thermal"]);
}

#[test]
fn iterate_over_device_types() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let cpus = dt.find_device_type("cpu").flat_map(|n| dt.node_name(&n)).collect::<Vec<&str>>();
    assert_eq!(cpus, vec!["cpu@0", "cpu@1", "cpu@2", "cpu@3"]);
}

#[test]
fn get_reg() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let uart = dt.find_by_path("/soc/serial@7e201000").unwrap();
    let uart_reg_raw = dt
        .property(&uart, "reg")
        .map(|p| dt.property_value_as_u32_iter(&p).collect::<Vec<u32>>())
        .unwrap();
    assert_eq!(uart_reg_raw, vec![0x7e20_1000, 0x200]);

    // Basic case - 1 addr and 1 length
    let uart_reg = dt.property_reg_iter(uart).collect::<Vec<RegBlock>>();
    assert_eq!(uart_reg, vec![RegBlock { addr: 0x7e20_1000, len: Some(0x200) }]);

    // Example with no length
    let spidev = dt.find_by_path("/soc/spi@7e204000/spidev@0").unwrap();
    let spidev_reg = dt.property_reg_iter(spidev).collect::<Vec<RegBlock>>();
    assert_eq!(spidev_reg, vec![RegBlock { addr: 0x0, len: None }]);

    // Example with > 1 reg
    let watchdog = dt.find_by_path("/soc/watchdog@7e100000").unwrap();
    let watchdog_reg = dt.property_reg_iter(watchdog).collect::<Vec<RegBlock>>();
    assert_eq!(
        watchdog_reg,
        vec![
            RegBlock { addr: 0x7e100000, len: Some(0x114) },
            RegBlock { addr: 0x7e00a000, len: Some(0x24) }
        ]
    );
}

#[test]
fn get_ranges() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    // Get raw reg
    let uart = dt.find_by_path("/soc/serial@7e201000").unwrap();
    let uart_reg = dt.property_reg_iter(uart).collect::<Vec<RegBlock>>();
    assert_eq!(uart_reg, vec![RegBlock { addr: 0x7e20_1000, len: Some(0x200) }]);

    // Get ranges for parent
    let soc = dt.parent(&uart).unwrap();
    let soc_ranges = dt.property_range_iter(soc).collect::<Vec<Range>>();
    assert_eq!(
        soc_ranges,
        vec![
            Range::Translated(RangeMapping {
                child_bus_addr: 0x7e000000,
                parent_bus_addr: 0x3f000000,
                len: 0x1000000
            }),
            Range::Translated(RangeMapping {
                child_bus_addr: 0x40000000,
                parent_bus_addr: 0x40000000,
                len: 0x1000
            }),
        ]
    );
}

#[test]
fn get_translated_reg() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    // Get translated reg, based on parent ranges
    let uart = dt.find_by_path("/soc/serial@7e201000").unwrap();
    let uart_reg = dt.property_translated_reg_iter(uart).collect::<Vec<TranslatedReg>>();
    assert_eq!(
        uart_reg,
        vec![TranslatedReg::Translated(RegBlock { addr: 0x3f20_1000, len: Some(0x200) })]
    );
}

#[test]
fn get_alias_node() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let serial0 = dt.alias_node("serial0").unwrap();
    assert_eq!(dt.node_name(&serial0).unwrap(), "serial@7e215040");
    assert_eq!(serial0, dt.find_by_path("/soc/serial@7e215040").unwrap());

    let uart0 = dt.alias_node("uart0").unwrap();
    assert_eq!(uart0, dt.find_by_path("/soc/serial@7e201000").unwrap());

    assert_eq!(dt.alias_node("nosuchalias"), None);
}

#[test]
fn get_node_reg() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let uart = dt.find_by_path("/soc/serial@7e201000").unwrap();
    let reg = dt.node_reg(uart, 0).unwrap();
    assert_eq!(reg, PhysRange::with_end(0x3f20_1000, 0x3f20_1200));
    assert_eq!(reg, dt.find_compatible_reg("arm,pl011", 0).unwrap());

    assert_eq!(dt.node_reg(uart, 1), None);
}

/// Two-cell parent addresses above 4 GiB, through one bus and through two,
/// and a device its bus does not map.
#[test]
fn get_node_reg_above_4g() {
    let dt = DeviceTree::new(TEST4_DTB).unwrap();

    let uart = dt.stdout_node().unwrap();
    assert_eq!(dt.node_name(&uart).unwrap(), "serial@7d001000");
    assert_eq!(dt.node_reg(uart, 0).unwrap(), PhysRange::with_end(0x10_7d00_1000, 0x10_7d00_1200));

    assert_eq!(
        dt.find_compatible_reg("r9,test-nested", 0).unwrap(),
        PhysRange::with_end(0x10_7c11_0000, 0x10_7c11_0040)
    );
    assert_eq!(dt.find_compatible_reg("r9,test-unreachable", 0), None);
}

/// The reservation block: one entry in the Raspberry Pi tree, none in the
/// Pi 3 tree, and one in the test3 tree.
#[test]
fn get_memreserve_ranges() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();
    let reserves = dt.memreserve_ranges().collect::<Vec<PhysRange>>();
    assert_eq!(reserves, vec![PhysRange::with_end(0x0, 0x1000)]);

    let dt = DeviceTree::new(TEST2_DTB).unwrap();
    assert!(dt.memreserve_ranges().next().is_none());

    let dt = DeviceTree::new(TEST3_DTB).unwrap();
    let reserves = dt.memreserve_ranges().collect::<Vec<PhysRange>>();
    assert_eq!(reserves, vec![PhysRange::with_end(0x8000_0000, 0x8000_2000)]);
}

/// The Raspberry Pi 3 tree's reserved-memory child has no reg, so nothing
/// is reserved.  The test3 tree has a firmware range, a multi-cell cma
/// range, and a child without a reg.
#[test]
#[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
fn get_reserved_memory_ranges() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();
    assert!(dt.reserved_memory_ranges().next().is_none());

    let dt = DeviceTree::new(TEST3_DTB).unwrap();
    let reserved = dt.reserved_memory_ranges().collect::<Vec<PhysRange>>();
    assert_eq!(
        reserved,
        vec![
            PhysRange::with_end(0x8000_0000, 0x8000_2000),
            PhysRange::with_end(0x9000_0000, 0x9010_0000),
            PhysRange::with_end(0x1_0000_0000, 0x1_0020_0000),
        ]
    );
}

/// The stock Pi 500 tree: its two disabled nvram children carry zero-sized
/// ranges, and both the nodes and the ranges are skipped, leaving only the
/// 512 KiB firmware range at 0.
#[test]
#[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
fn get_reserved_memory_ranges_of_the_pi_500() {
    let dt = DeviceTree::new(PI500_DTB).unwrap();
    let reserved = dt.reserved_memory_ranges().collect::<Vec<PhysRange>>();
    assert_eq!(reserved, vec![PhysRange::with_end(0x0, 0x80000)]);
}

#[test]
fn get_stdout_node() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();
    assert_eq!(dt.stdout_path(), None);
    assert_eq!(dt.stdout_node(), None);

    let dt = DeviceTree::new(TEST2_DTB).unwrap();
    assert_eq!(dt.stdout_path(), Some("serial0"));

    let node = dt.stdout_node().unwrap();
    assert_eq!(dt.node_name(&node).unwrap(), "serial@9000000");
    assert_eq!(node, dt.find_by_path("/soc/serial@9000000").unwrap());
    assert_eq!(dt.node_reg(node, 0).unwrap(), PhysRange::with_end(0x0900_0000, 0x0900_1000));

    let console = dt.alias_node("console").unwrap();
    assert_eq!(dt.node_name(&console).unwrap(), "serial@9001000");
}

/// The status property decides whether a node is enabled: no status, "okay"
/// and "ok" enable it, and anything else disables it.
#[test]
fn node_is_enabled() {
    let dt = DeviceTree::new(TEST1_DTB).unwrap();

    let soc = dt.find_by_path("/soc").unwrap();
    assert!(dt.node_is_enabled(&soc));

    let txp = dt.find_by_path("/soc/txp@7e004000").unwrap();
    assert!(!dt.node_is_enabled(&txp));

    let cprman = dt.find_by_path("/soc/cprman@7e101000").unwrap();
    assert!(dt.node_is_enabled(&cprman));

    let dt = DeviceTree::new(TEST5_DTB).unwrap();

    let ok = dt.find_by_path("/soc/serial@9001000").unwrap();
    assert!(dt.node_is_enabled(&ok));

    let disabled = dt.find_by_path("/soc/serial@9000000").unwrap();
    assert!(!dt.node_is_enabled(&disabled));

    let disabled_memory = dt.find_by_path("/memory@0").unwrap();
    assert!(!dt.node_is_enabled(&disabled_memory));

    let memory = dt.find_by_path("/memory@1000").unwrap();
    assert!(dt.node_is_enabled(&memory));
}

/// RP1's UART is behind a PCI root complex, whose bus has three address
/// cells.  The debug UART is not.
#[test]
#[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
fn get_node_reg_behind_the_pi_500_root_complex() {
    let dt = DeviceTree::new(PI500_DTB).unwrap();

    let serial0 = dt.alias_node("serial0").unwrap();
    assert_eq!(serial0, dt.find_by_path("/axi/pcie@1000120000/rp1/serial@30000").unwrap());
    assert_eq!(
        dt.node_reg(serial0, 0).unwrap(),
        PhysRange::with_end(0x1f_0003_0000, 0x1f_0003_0100)
    );

    let debug = dt.stdout_node().unwrap();
    assert_eq!(dt.node_reg(debug, 0).unwrap(), PhysRange::with_end(0x10_7d00_1000, 0x10_7d00_1200));
}

/// A PCI address is translated by the range of its own address space, though
/// ranges of other spaces hold the same address.  Configuration space has no
/// range.
#[test]
fn pci_ranges_translate_only_their_own_space() {
    let dt = DeviceTree::new(TEST6_DTB).unwrap();

    let uart = dt.find_compatible("arm,pl011-axi").next().unwrap();
    assert_eq!(dt.node_reg(uart, 0).unwrap(), PhysRange::with_end(0x12_0003_0000, 0x12_0003_0100));

    let device = dt.find_compatible("r9,test-pci-regs").next().unwrap();
    assert_eq!(
        dt.property_translated_reg_iter(device).collect::<Vec<TranslatedReg>>(),
        vec![
            TranslatedReg::Unreachable,
            TranslatedReg::Translated(RegBlock { addr: 0x11_0000_0100, len: Some(0x10) }),
            TranslatedReg::Translated(RegBlock { addr: 0x12_0000_0200, len: Some(0x20) }),
            TranslatedReg::Translated(RegBlock { addr: 0x13_0000_0300, len: Some(0x30) }),
        ]
    );
}

#[test]
fn boot_args_are_found_by_key() {
    let values = |dtb, key| {
        let dt = DeviceTree::new(dtb).unwrap();
        dt.boot_args(key).map(str::to_string).collect::<Vec<String>>()
    };

    assert_eq!(values(TEST6_DTB, "console"), ["tty1", "/bus@0/gic@0", "uart"]);
    assert_eq!(values(TEST6_DTB, "consoleblank"), ["0"]);
    assert_eq!(values(TEST6_DTB, "root"), ["PARTUUID=1-2"]);
    assert!(values(TEST6_DTB, "cons").is_empty());
    assert!(values(TEST6_DTB, "quiet").is_empty());

    assert_eq!(values(PI500_DTB, "reboot"), ["w"]);
    assert!(values(PI500_DTB, "console").is_empty());
}

/// The test3 tree has no `/chosen`, and test2's has no `bootargs`.
#[test]
fn boot_args_without_any_are_empty() {
    let dt = DeviceTree::new(TEST3_DTB).unwrap();
    assert_eq!(dt.find_by_path("/chosen"), None);
    assert_eq!(dt.boot_args("console").next(), None);

    let dt = DeviceTree::new(TEST2_DTB).unwrap();
    assert!(dt.find_by_path("/chosen").is_some());
    assert_eq!(dt.boot_args("console").next(), None);
}

/// A controller is found through the root's `interrupt-parent`, through a
/// parent that is a controller, and through a node's own.
#[test]
fn interrupt_controller() {
    let dt = DeviceTree::new(TEST6_DTB).unwrap();
    let gic = dt.node_by_phandle(1).unwrap();
    assert_eq!(gic, dt.find_compatible("arm,gic-400").next().unwrap());
    assert_eq!(dt.node_by_phandle(0x1234), None);

    let timer = dt.find_by_path("/bus@0/timer@4000").unwrap();
    assert_eq!(dt.interrupt_controller(&timer), Some(gic));

    let uart = dt.path_or_alias_node("uart").unwrap();
    assert_eq!(dt.interrupt_controller(&uart), dt.find_by_path("/pcie@1000000000"));

    let dt = DeviceTree::new(PI500_DTB).unwrap();
    let serial0 = dt.alias_node("serial0").unwrap();
    assert_eq!(dt.interrupt_controller(&serial0), dt.find_by_path("/axi/pcie@1000120000/rp1"));

    let dt = DeviceTree::new(TEST5_DTB).unwrap();
    assert_eq!(dt.interrupt_controller(&dt.stdout_node().unwrap()), None);
}
