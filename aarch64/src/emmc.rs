//! The Pi 4's SD card.  The driver is [`port::sd`]; this finds the controllers in the device
//! tree, and gives the one with the card its registers and its interrupt.
//!
//! The card slot is on the controller called EMMC2.  QEMU's `raspi4b` has its card on the older
//! one, where the board has its radio, which doesn't answer as a card of memory does.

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
const CONTROLLERS: [&str; 2] = ["brcm,bcm2711-emmc2", "brcm,bcm2835-sdhci"];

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

/// Serve the first card that a controller has, if there is one, as a disk.  The controllers share
/// an interrupt, so all are silent before one is live.
pub fn init(dt: &DeviceTree) {
    let mut found = None;
    for name in CONTROLLERS {
        for node in dt.find_compatible(name).filter(|node| dt.node_is_enabled(node)) {
            match start(dt, node, found.is_none()) {
                Ok(Some(card)) => found = Some((node, card)),
                Ok(None) => {}
                Err(err) => println!("sd card: a controller is left alone: {err}"),
            }
        }
    }
    if let Some((node, card)) = found
        && let Err(err) = serve(dt, node, card)
    {
        println!("sd card: left alone: {err}");
    }
}

/// Silence the controller of `node`, and if its card `is_wanted`, start both.
fn start(dt: &DeviceTree, node: Node, is_wanted: bool) -> Result<Option<Card<Mmio>>> {
    let range = dt.node_reg(node, 0).ok_or("its node has no registers")?;
    if range.size() < REGISTERS_LEN {
        return Err("its node has too few registers");
    }
    let regs = map_device_register(range, PageSize::Page4K)?;
    silence(&regs);
    if is_wanted { Card::start(regs) } else { Ok(None) }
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
