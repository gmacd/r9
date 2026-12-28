//! The SD card of the Pi 4 and the Pi 500+.  The driver is [`port::sd`]; this finds the
//! controllers in the device tree, and gives the one with the card its registers and its
//! interrupt.
//!
//! The Pi 4 has its card slot on the controller called EMMC2.  QEMU's `raspi4b` has its card on
//! the older one, where the board has its radio, which doesn't answer as a card of memory does.
//!
//! The Pi 500+ has two controllers of one kind, and the one that is not for a card to be put in is
//! its radio's, which is left alone.  The card in the slot is only read, as writing was not tried
//! there.

use port::Result;
use port::devsd::{DISKS, Disk};
use port::fdt::{DeviceTree, Node};
use port::once::Once;
use port::println;
use port::sd::{Card, Registers, silence};

use crate::deviceutil::map_device_register;
use crate::gic;
use crate::io::Mmio;
use crate::vm::PageSize;

/// The controllers, the one with the board's slot first.
const CONTROLLERS: [&str; 3] = ["brcm,bcm2711-emmc2", "brcm,bcm2835-sdhci", PI_5];

/// The controllers of the Pi 5 family.
const PI_5: &str = "brcm,bcm2712-sdhci";

/// The bytes of registers that a controller has.
const REGISTERS_LEN: usize = 0x100;

impl Registers for Mmio {
    fn read32(&self, offset: usize) -> u32 {
        Mmio::read32(self, offset)
    }

    fn write32(&self, offset: usize, value: u32) {
        Mmio::write32(self, offset, value)
    }
}

static CARD: Once<Card<Mmio>> = Once::new();

/// Serve the first card that a controller has, if there is one, as a disk.  The Pi 4's controllers
/// share an interrupt, so all are silent before one is live.
pub fn init(dt: &DeviceTree) {
    let mut found = None;
    for node in controllers(dt) {
        match start(dt, node, found.is_none()) {
            Ok(Some(card)) => found = Some((node, card)),
            Ok(None) => {}
            Err(err) => println!("sd card: a controller is left alone: {err}"),
        }
    }
    if let Some((node, card)) = found
        && let Err(err) = serve(dt, node, card)
    {
        println!("sd card: left alone: {err}");
    }
}

/// The controllers that may have a card, the first choice first.
fn controllers<'a>(dt: &'a DeviceTree) -> impl Iterator<Item = Node> + 'a {
    CONTROLLERS.iter().flat_map(|name| dt.find_compatible(name)).filter(|node| {
        let is_radio =
            dt.node_is_compatible(node, PI_5) && dt.property(node, "non-removable").is_some();
        dt.node_is_enabled(node) && !is_radio
    })
}

/// Whether the card of the controller of `node` is only read.
fn is_read_only(dt: &DeviceTree, node: Node) -> bool {
    dt.node_is_compatible(&node, PI_5)
}

/// Silence the controller of `node`, and if its card `is_wanted`, start both.
fn start(dt: &DeviceTree, node: Node, is_wanted: bool) -> Result<Option<Card<Mmio>>> {
    let range = dt.node_reg(node, 0).ok_or("its node has no registers")?;
    if range.size() < REGISTERS_LEN {
        return Err("its node has too few registers");
    }
    let regs = map_device_register(range, PageSize::Page4K)?;
    silence(&regs);
    if !is_wanted {
        return Ok(None);
    }
    let card = Card::start(regs, clock(dt, node))?;
    Ok(if is_read_only(dt, node) { card.map(Card::read_only) } else { card })
}

/// The rate of the clock of `node` in hertz, if it is a fixed one.
fn clock(dt: &DeviceTree, node: Node) -> Option<u32> {
    let number = |node, name| dt.property_value_as_u32(&dt.property(&node, name)?);
    number(dt.node_by_phandle(number(node, "clocks")?)?, "clock-frequency")
}

/// Keep `card`, take the interrupt of its controller, that of `node`, and serve it.
fn serve(dt: &DeviceTree, node: Node, card: Card<Mmio>) -> Result<()> {
    let interrupt = gic::intid_from_dt(dt, node, 0)?;
    let trigger = gic::trigger_from_dt(dt, node, 0)?;
    let card = CARD.set(card).map_err(|_| "there is one already")?;
    gic::enable_as(interrupt, trigger, |_| {
        if let Some(card) = CARD.get() {
            card.interrupt();
        }
    })?;
    card.go_live();
    let n = DISKS.register(card)?;
    let geometry = card.geometry();
    println!("sd{n}: card, {} sectors of {}", geometry.sectors, geometry.sector_size);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    /// Where the controllers are, whether each is only read, and its clock.
    fn found(dtb: &[u8]) -> Vec<(u64, bool, Option<u32>)> {
        let dt = DeviceTree::new(dtb).unwrap();
        controllers(&dt)
            .map(|node| {
                let start = dt.node_reg(node, 0).unwrap().start.addr();
                (start, is_read_only(&dt, node), clock(&dt, node))
            })
            .collect()
    }

    #[test]
    fn the_pi_500s_slot_is_only_read_and_its_radio_is_left_alone() {
        assert_eq!(found(PI500_DTB), [(0x10_00ff_f000, true, Some(200_000_000))]);
    }

    #[test]
    fn the_pi_4_has_two_controllers() {
        assert_eq!(found(RPI4_DTB), [(0xfe34_0000, false, None), (0xfe30_0000, false, None)]);
    }
}
