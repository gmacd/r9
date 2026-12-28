//! The virtio devices of QEMU's `virt` machine, whose device tree has a node for each of
//! 32 places a device can be.  The driver is [`port::virtio`]; this finds the block
//! devices, up to [`NDISKS`], in the order of the tree, and gives each its registers, its
//! memory and its interrupt.  Neither board has any.

use port::Result;
use port::devsd::{DISKS, Disk, NDISKS};
use port::fdt::{DeviceTree, Node};
use port::once::Once;
use port::println;
use port::virtio::blk::{Block, SHARED_LEN};
use port::virtio::queue::Shared;
use port::virtio::{BLOCK_DEVICE, REGISTERS_LEN, Registers, device_id};

use crate::deviceutil::{alloc_coherent, complete_accesses, map_device_register};
use crate::gic;
use crate::io::Mmio;
use crate::vm::PageSize;

impl Registers for Mmio {
    fn read32(&self, offset: usize) -> u32 {
        Mmio::read32(self, offset)
    }

    fn write32(&self, offset: usize, value: u32) {
        Mmio::write32(self, offset, value)
    }

    fn barrier(&self) {
        complete_accesses();
    }
}

/// A block device and its interrupt.
struct BlockDevice {
    interrupt: usize,
    disk: Block<Mmio>,
}

static DEVICES: [Once<BlockDevice>; NDISKS] = [const { Once::new() }; NDISKS];

/// Start every block device, and serve it as a disk.  One that can't be is left alone.
pub fn init(dt: &DeviceTree) {
    for node in dt.find_compatible("virtio,mmio").filter(|node| dt.node_is_enabled(node)) {
        let regs = match find(dt, node) {
            Ok(Some(regs)) => regs,
            Ok(None) => continue,
            Err(err) => {
                println!("virtio: {err}");
                continue;
            }
        };
        let Some(place) = DEVICES.iter().find(|place| place.get().is_none()) else {
            println!("virtio: no more than {NDISKS} disks are served");
            return;
        };
        if let Err(err) = start(dt, node, regs, place) {
            println!("virtio: disk left alone: {err}");
        }
    }
}

/// The registers of the block device of `node`, if it has one.
fn find(dt: &DeviceTree, node: Node) -> Result<Option<Mmio>> {
    let range = dt.node_reg(node, 0).ok_or("a node has no registers")?;
    if range.size() < REGISTERS_LEN {
        return Err("a node has too few registers");
    }
    let regs = map_device_register(range, PageSize::Page4K)?;
    Ok((device_id(&regs)? == Some(BLOCK_DEVICE)).then_some(regs))
}

/// Start the block device of `node`, keep it in `place` once it has started, and serve it.
/// The device must read and write memory through the caches, as the kernel does.
fn start(dt: &DeviceTree, node: Node, regs: Mmio, place: &'static Once<BlockDevice>) -> Result<()> {
    if dt.property(&node, "dma-coherent").is_none() {
        return Err("it is not coherent with the caches");
    }
    let interrupt = gic::intid_from_dt(dt, node, 0)?;
    let trigger = gic::trigger_from_dt(dt, node, 0)?;
    let disk = Block::start(regs, || {
        let (range, physical) = alloc_coherent(SHARED_LEN)?;
        // SAFETY: the pages were just allocated and mapped, for this device alone, and are
        // never given back.
        Ok(unsafe { Shared::new(range, physical.start) })
    })?;
    let device = place.set(BlockDevice { interrupt, disk }).map_err(|_| "its place is taken")?;
    gic::enable_as(interrupt, trigger, handle)?;
    device.disk.interrupt();
    let n = DISKS.register(&device.disk)?;
    let geometry = device.disk.geometry();
    println!("sd{n}: virtio, {} sectors of {}", geometry.sectors, geometry.sector_size);
    Ok(())
}

/// Take the interrupt `id` for the device it belongs to.
fn handle(id: usize) {
    let devices = DEVICES.iter().filter_map(Once::get);
    for device in devices.filter(|device| device.interrupt == id) {
        device.disk.interrupt();
    }
}
