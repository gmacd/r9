//! Devices of the OASIS specification "Virtual I/O Device (VIRTIO) Version 1.2", whose
//! sections are cited here as VIRTIO: the registers of the MMIO transport (4.2.2) and
//! the start of a device through them (3.1.1, 4.2.3.1).  [`queue`] is the split virtqueue
//! and [`blk`] the block device.
//!
//! The machine finds a device's registers, maps them and gives them as [`Registers`].
//! There is no direct map of physical memory, so what a device reads and writes is one
//! [`Shared`](queue::Shared) block that the machine allocates once for each device, whose
//! addresses for the kernel and for the device are both known.
//!
//! Only the current interface is driven: a device without VIRTIO_F_VERSION_1, or whose
//! transport is the legacy one, is refused.

pub mod blk;
pub mod queue;
#[cfg(test)]
mod tests;

/// The bytes the registers of a device take, its configuration space included, as far as
/// a driver here looks.
pub const REGISTERS_LEN: usize = 0x200;

/// The device ID of a block device (VIRTIO 5.2.1).
pub const BLOCK_DEVICE: u32 = 2;

/// The register offsets (VIRTIO 4.2.2, table 4.1).
const MAGIC_VALUE: usize = 0x000;
const VERSION: usize = 0x004;
const DEVICE_ID: usize = 0x008;
const DEVICE_FEATURES: usize = 0x010;
const DEVICE_FEATURES_SEL: usize = 0x014;
const DRIVER_FEATURES: usize = 0x020;
const DRIVER_FEATURES_SEL: usize = 0x024;
const QUEUE_SEL: usize = 0x030;
const QUEUE_NUM_MAX: usize = 0x034;
const QUEUE_NUM: usize = 0x038;
const QUEUE_READY: usize = 0x044;
const QUEUE_NOTIFY: usize = 0x050;
const INTERRUPT_STATUS: usize = 0x060;
const INTERRUPT_ACK: usize = 0x064;
const STATUS: usize = 0x070;
const QUEUE_DESC: usize = 0x080;
const QUEUE_DRIVER: usize = 0x090;
const QUEUE_DEVICE: usize = 0x0a0;
const CONFIG_GENERATION: usize = 0x0fc;
const CONFIG: usize = 0x100;

/// What [`MAGIC_VALUE`] reads as: "virt".
const MAGIC: u32 = 0x7472_6976;

/// The [`VERSION`] of the transport that is not legacy.
const CURRENT_VERSION: u32 = 2;

/// The bits of [`STATUS`] (VIRTIO 2.1).
const ACKNOWLEDGE: u32 = 1;
const DRIVER: u32 = 2;
const DRIVER_OK: u32 = 4;
const FEATURES_OK: u32 = 8;
const DEVICE_NEEDS_RESET: u32 = 64;
const FAILED: u32 = 128;

/// The bits of [`INTERRUPT_STATUS`]: a buffer was used, and the configuration changed.
const USED_BUFFER: u32 = 1;
const CONFIG_CHANGE: u32 = 2;

/// The feature bit of a device that is not a legacy one (VIRTIO 6).
const VERSION_1: u64 = 1 << 32;

/// How often a register that should settle is read before the device is given up.
const TRIES: usize = 1000;

/// The registers of one device, which are read and written 32 bits at a time.
pub trait Registers {
    fn read32(&self, offset: usize) -> u32;
    fn write32(&self, offset: usize, value: u32);

    /// Order every access before this, to memory or to a register, before every one
    /// after it, as the device sees them.
    fn barrier(&self);
}

/// The ID of the device behind `regs`, or `None` for a place that has none, which is not
/// an error (VIRTIO 4.2.2.2).
pub fn device_id(regs: &impl Registers) -> crate::Result<Option<u32>> {
    if regs.read32(MAGIC_VALUE) != MAGIC {
        return Err("not a virtio device");
    }
    let version = regs.read32(VERSION);
    match regs.read32(DEVICE_ID) {
        0 => Ok(None),
        _ if version != CURRENT_VERSION => Err("a legacy virtio device"),
        id => Ok(Some(id)),
    }
}

/// Set `bit` of the device's status, as well as those that are set.
fn add_status(regs: &impl Registers, bit: u32) {
    regs.write32(STATUS, regs.read32(STATUS) | bit);
}

/// Give the device up.
fn fail(regs: &impl Registers) {
    add_status(regs, FAILED);
}

/// The first six steps of a device's start (VIRTIO 3.1.1): reset it, say that there is a
/// driver, and settle the features, which are those of `wanted` that the device offers,
/// with [`VERSION_1`], which it must.  Gives the features.
fn negotiate(regs: &impl Registers, wanted: u64) -> crate::Result<u64> {
    regs.write32(STATUS, 0);
    if !(0..TRIES).any(|_| regs.read32(STATUS) == 0) {
        return Err("the device does not reset");
    }
    add_status(regs, ACKNOWLEDGE);
    add_status(regs, DRIVER);

    let word = |n: u32| {
        regs.write32(DEVICE_FEATURES_SEL, n);
        u64::from(regs.read32(DEVICE_FEATURES)) << (32 * n)
    };
    let offered = word(0) | word(1);
    if offered & VERSION_1 == 0 {
        return Err("the device offers only the legacy interface");
    }
    let features = offered & (wanted | VERSION_1);
    for n in 0..2 {
        regs.write32(DRIVER_FEATURES_SEL, n);
        regs.write32(DRIVER_FEATURES, (features >> (32 * n)) as u32);
    }
    add_status(regs, FEATURES_OK);
    if regs.read32(STATUS) & FEATURES_OK == 0 {
        return Err("the device refuses the features");
    }
    Ok(features)
}

/// Run `read`, which reads the configuration space, until that did not change meanwhile
/// (VIRTIO 4.2.2, ConfigGeneration).
fn read_config<T>(regs: &impl Registers, read: impl Fn() -> T) -> crate::Result<T> {
    for _ in 0..TRIES {
        let before = regs.read32(CONFIG_GENERATION);
        let config = read();
        if regs.read32(CONFIG_GENERATION) == before {
            return Ok(config);
        }
    }
    Err("the device's configuration does not settle")
}

/// Take the device's interrupt: acknowledge what it is for until nothing is left, and give
/// what that was, as bits of [`INTERRUPT_STATUS`].
///
/// The line is high while any bit is set (VIRTIO 4.2.3.4), and an interrupt controller that
/// takes edges sees the next event only if the line has fallen.  A bit that is set between
/// the read and the acknowledgement keeps it high, so only a read of 0 will do, which also
/// says that the acknowledgement has arrived.  The look at the used ring comes after this,
/// so that a buffer the device uses after that look interrupts again.
fn acknowledge_interrupt(regs: &impl Registers) -> u32 {
    let mut events = 0;
    for _ in 0..TRIES {
        let new = regs.read32(INTERRUPT_STATUS) & (USED_BUFFER | CONFIG_CHANGE);
        if new == 0 {
            break;
        }
        regs.write32(INTERRUPT_ACK, new);
        events |= new;
    }
    events
}
