//! The BCM2712's HDMI port that shows the screen: what the firmware has set up.
//!
//! The registers are described in `spike/hardware/bcm2712-hdmi-audio.md`.  This only reads
//! them.

use port::Result;
use port::fdt::DeviceTree;
use port::mem::PhysRange;

use crate::deviceutil::map_device_register;
use crate::io::Mmio;
use crate::{display, mailbox, vm};

#[cfg(not(test))]
use port::println;

const PORTS: [&str; 2] = ["brcm,bcm2712-hdmi0", "brcm,bcm2712-hdmi1"];
const CLOCK_GATES: &str = "brcm,brcm2711-dvp";
const DMA: &str = "brcm,bcm2712-dma";

/// The entries of a port's `reg` property.
const CORE: usize = 0;
const PHY: usize = 2;
const RATE_MANAGER: usize = 3;
const PACKETS: usize = 4;
const FIFO: usize = 8;

/// The firmware's number for the clock of the HDMI core.  While it is off, an access to
/// the core's registers never ends.
const CORE_CLOCK: u32 = 13;
const PIXEL_CLOCK: u32 = 9;
const PIXEL_PATH_CLOCK: u32 = 14;

/// Say what the port that shows the screen is set to.
pub fn init(dt: &DeviceTree) {
    let Some(port) = display::port() else {
        return;
    };
    if let Err(err) = look(dt, port) {
        println!("hdmi{port}: {err}");
    }
}

fn look(dt: &DeviceTree, port: usize) -> Result<()> {
    for id in [CORE_CLOCK, PIXEL_PATH_CLOCK, PIXEL_CLOCK] {
        match mailbox::get_clock(id) {
            Ok(clock) => println!("hdmi{port}: clock {id}: {clock:?}"),
            Err(err) => println!("hdmi{port}: clock {id}: {err}"),
        }
    }
    print_edid(port);
    let core_clock = mailbox::get_clock(CORE_CLOCK).map_err(|_| "its clock is not known")?;
    if !core_clock.on || core_clock.rate == 0 {
        return Err("its clock is off");
    }

    let node = dt.find_compatible(PORTS[port]).next().ok_or("it is not in the tree")?;
    let block = |index| dt.node_reg(node, index).ok_or("it lacks registers");
    let gates = dt.find_compatible_reg(CLOCK_GATES, 0).ok_or("it has no clock gates")?;
    let base = gates.start;
    let registers =
        map_device_register(PhysRange::new(base, block(PACKETS)?.end), vm::PageSize::Page4K)?;
    let offset = |index| Ok::<_, &'static str>((block(index)?.start.addr() - base.addr()) as usize);

    print(port, "resets and gates", &registers, 0, &[0x4, 0x8]);
    print(port, "hot plug", &registers, offset(CORE)?, &[0x1c8]);
    print(port, "mode", &registers, offset(CORE)?, &[0xe8]);
    print(port, "timings", &registers, offset(CORE)?, &[0xec, 0xf0, 0xf4, 0xf8, 0x100, 0x104]);
    print(port, "video fifo, scrambler", &registers, offset(CORE)?, &[0x7c, 0x1e4]);
    print(port, "general control", &registers, offset(CORE)?, &[0x194, 0x198]);
    print(port, "pll", &registers, offset(RATE_MANAGER)?, &[0x18]);
    print(port, "pll divider", &registers, offset(PHY)?, &[0x2c]);
    print(port, "packets", &registers, offset(CORE)?, &[0xc4, 0xcc]);
    let avi: [usize; 9] = core::array::from_fn(|i| 0x48 + 4 * i);
    print(port, "avi packet", &registers, offset(PACKETS)?, &avi);
    let audio: [usize; 9] = core::array::from_fn(|i| 0x90 + 4 * i);
    print(port, "audio packet", &registers, offset(PACKETS)?, &audio);
    print(port, "audio", &registers, offset(CORE)?, &[0xa4, 0xa8, 0xc0, 0xd0, 0xd4, 0xd8]);

    let fifo = map_device_register(block(FIFO)?, vm::PageSize::Page4K)?;
    print(port, "video control", &fifo, 0, &[0x44 + 4 * port]);
    print(port, "frames", &fifo, 0, &[0x60 + 4 * port, 0x60 + 4 * port]);
    let own = 0x20 * port;
    print(port, "audio fifo", &fifo, own, &[0x10, 0x14, 0x18, 0x20]);

    let dma = dt.find_compatible(DMA).nth(1).ok_or("there is no second DMA controller")?;
    let dma = dt.node_reg(dma, 0).ok_or("the DMA controller has no registers")?;
    let dma = map_device_register(dma, vm::PageSize::Page4K)?;
    for channel in 0..5 {
        print(port, "dma channel", &dma, 0x100 * channel, &[0x0, 0x4, 0xc, 0x10, 0x28]);
    }
    println!("hdmi{port}: looked");
    Ok(())
}

fn print(port: usize, name: &str, registers: &Mmio, base: usize, offsets: &[usize]) {
    for offset in offsets {
        let value = registers.read32(base + offset);
        println!("hdmi{port}: {name}: {base:#x}+{offset:#x} = {value:#010x}");
    }
}

/// Print the part of the EDID that tells of sound.  The first block has the display's
/// serial number, which is not for a log.
fn print_edid(port: usize) {
    match mailbox::get_edid_block(0) {
        Ok(block) => println!("hdmi{port}: edid: {} more blocks", block[31] >> 16 & 0xff),
        Err(err) => println!("hdmi{port}: edid: {err}"),
    }
    match mailbox::get_edid_block(1) {
        Ok(block) => {
            for (i, words) in block.as_chunks::<4>().0.iter().enumerate() {
                let [a, b, c, d] = words.map(u32::swap_bytes);
                println!("hdmi{port}: edid: {:3}: {a:08x} {b:08x} {c:08x} {d:08x}", 128 + 16 * i);
            }
        }
        Err(err) => println!("hdmi{port}: edid: block 1: {err}"),
    }
}
