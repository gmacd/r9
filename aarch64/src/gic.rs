//! Driver for the GICv2 interrupt controller (Arm IHI 0048B.b).
//!
//! Each CPU sets up its own interface.  Shared interrupts all go to the CPU that boots,
//! and every interrupt has the same priority, so interrupts don't nest.

use core::hint::spin_loop;
use core::sync::atomic::{AtomicU32, AtomicUsize, Ordering};

use port::Result;
use port::arch::cpu_id;
use port::fdt::{DeviceTree, Node};
use port::mach::MAX_CPUS;
use port::mcslock::IrqLock;
use port::mem::PhysRange;
use port::once::Once;
use port::println;

use crate::deviceutil::{Registers, complete_accesses, map_device_register};
use crate::io::Mmio;
use crate::vm;

const GICD_CTLR: usize = 0x000;
const GICD_TYPER: usize = 0x004;
const GICD_ISENABLER: usize = 0x100;
const GICD_ICENABLER: usize = 0x180;
const GICD_ISPENDR: usize = 0x200;
const GICD_ICPENDR: usize = 0x280;
const GICD_IPRIORITYR: usize = 0x400;
const GICD_ITARGETSR: usize = 0x800;
const GICD_ICFGR: usize = 0xc00;
const GICD_SGIR: usize = 0xf00;

const GICC_CTLR: usize = 0x00;
const GICC_PMR: usize = 0x04;
const GICC_IAR: usize = 0x0c;

/// The value written to GICC_EOIR must be the one read from GICC_IAR
/// (IHI 0048B.b, 4.4.5).
const GICC_EOIR: usize = 0x10;

/// Bit 0 of GICD_CTLR and of GICC_CTLR enables the interrupts this kernel can
/// see: every interrupt on a GIC without the Security Extensions, as in QEMU,
/// and Group 1 when a Non-secure kernel runs on a GIC with them.  There, Secure
/// firmware must already have put the interrupts in Group 1, because only it
/// can (IHI 0048B.b, 4.3.1 and 4.4.1).
const CTLR_ENABLE: u32 = 1;

/// GICD_TYPER.ITLinesNumber (IHI 0048B.b, 4.3.2)
const TYPER_IT_LINES_NUMBER: u32 = 0x1f;

/// GICC_IAR's interrupt ID field (IHI 0048B.b, 4.4.4)
const IAR_INTERRUPT_ID: u32 = 0x3ff;

/// GICD_SGIR.TargetListFilter value that forwards the SGI only to the CPU
/// that wrote it (IHI 0048B.b, 4.3.15).
const SGIR_TO_SELF: u32 = 0b10 << 24;

/// GICD_SGIR.TargetListFilter value that forwards the SGI to every CPU but the
/// one that wrote it.
const SGIR_TO_OTHERS: u32 = 0b01 << 24;

/// Where GICD_SGIR has CPUTargetList, the CPU interfaces that get the SGI when TargetListFilter
/// is 0.
const SGIR_TARGETS_SHIFT: u32 = 16;

/// Interrupt IDs run from 0 to 1019.  IDs 1020-1023 are reserved, and are
/// what GICC_IAR returns for a spurious interrupt (IHI 0048B.b, 3.2.5).
const MAX_IDS: usize = 1020;

/// IDs 0-15 are SGIs and 16-31 are PPIs.  Both are per-CPU, and their
/// targets are read-only, reading as this CPU's own (IHI 0048B.b, 4.3.12).
pub const FIRST_SPI: usize = 32;
const FIRST_PPI: usize = 16;

/// Each `interrupts` property entry is three cells: the interrupt
/// controller's map cell, the interrupt number, and the flags.
const CELLS_PER_ENTRY: usize = 3;

/// The flags of a shared interrupt that the GIC can take: a rising edge or a high level
/// (IHI 0048B.b, 1.4.2).
const RISING_EDGE: u32 = 1;
const HIGH_LEVEL: u32 = 4;

/// The priority given to every interrupt.  A lower value is a higher
/// priority, and so it must be numerically lower than the GICC_PMR mask.
const PRIORITY: u32 = 0xa0;

/// GICC_PMR value that lets every priority through (IHI 0048B.b, 4.4.2).
const PRIORITY_MASK_NONE: u32 = 0xff;

/// What the GIC takes for an interrupt.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Trigger {
    /// Each time the line rises.
    Edge,
    /// As long as the line is high.
    Level,
}

/// What an interrupt runs.  It is given the interrupt's ID.
pub type Handler = fn(usize);

#[derive(Clone, Copy)]
struct Regs {
    dist: Mmio,
    cpu: Mmio,
    num_ids: usize,
}

/// Held to enable an interrupt and set its handler.  No interrupt takes it.
static GIC: IrqLock<()> = IrqLock::new("gic", ());

/// The [`Handler`] of each interrupt that has one.  [`irq`] looks here without a lock.
static HANDLERS: [Once<Handler>; MAX_IDS] = [const { Once::new() }; MAX_IDS];

/// Set the handler of interrupt `id`, for good.  The barrier completes the store before the
/// caller enables the interrupt, so every CPU that takes it finds the handler.
fn set_handler(id: usize, handler: Handler) -> Result<()> {
    HANDLERS[id].set(handler).map_err(|_| "the gic interrupt already has a handler")?;
    complete_accesses();
    Ok(())
}

/// The registers, if `id` is a shared interrupt that has no handler yet.
fn regs_for_new(id: usize) -> Result<Regs> {
    let regs = *REGS.get().ok_or("the gic is not initialised")?;
    if id < FIRST_SPI || id >= regs.num_ids {
        return Err("the gic has no such shared interrupt");
    }
    if HANDLERS[id].get().is_some() {
        return Err("the gic interrupt already has a handler");
    }
    Ok(regs)
}

/// The registers, once they are mapped.  They are outside the lock, so that a CPU that
/// panics while it holds that can still stop the others.
static REGS: Once<Regs> = Once::new();

/// The bit of each CPU's interface in a list of targets, by the CPU's number, which need not be
/// that of the interface.  It is 0 until the CPU has set up its interface.
static INTERFACES: [AtomicU32; MAX_CPUS] = [const { AtomicU32::new(0) }; MAX_CPUS];

fn regs() -> Regs {
    *REGS.get().expect("gic: not initialised")
}

/// The GIC's node, from either GICv2 compatible string.  Nodes marked
/// disabled are skipped.
pub fn find_gic(dt: &DeviceTree) -> Option<Node> {
    fn first_enabled_node(dt: &DeviceTree, compatible: &str) -> Option<Node> {
        dt.find_compatible(compatible).find(|node| dt.node_is_enabled(node))
    }
    first_enabled_node(dt, "arm,gic-400").or_else(|| first_enabled_node(dt, "arm,cortex-a15-gic"))
}

/// The GIC's reg entry at `index`: the distributor is entry 0 and the CPU
/// interface is entry 1.
fn find_gic_reg(dt: &DeviceTree, index: usize) -> Option<PhysRange> {
    dt.node_reg(find_gic(dt)?, index)
}

/// The GIC interrupt ID of the `interrupts` property entry at `index` of
/// `node`.  Each entry is three cells, type, number and flags: type 0 is an
/// SPI, ID 32 plus its number, and type 1 a PPI, ID 16 plus its number.  An
/// error if the node's interrupts belong to another interrupt controller,
/// whose entries mean something else.
pub fn intid_from_dt(dt: &DeviceTree, node: Node, index: usize) -> Result<usize> {
    let prop = dt.property(&node, "interrupts").ok_or("node has no interrupts")?;
    let controller = dt.interrupt_controller(&node).ok_or("node has no interrupt controller")?;
    if find_gic(dt) != Some(controller) {
        return Err("interrupt is not a gic interrupt");
    }
    let mut cells = dt.property_value_as_u32_iter(&prop);
    let type_cell = cells.nth(CELLS_PER_ENTRY * index);
    let number_cell = cells.next();
    match (type_cell, number_cell) {
        (Some(0), Some(number)) => Ok(FIRST_SPI + number as usize),
        (Some(1), Some(number)) => Ok(FIRST_PPI + number as usize),
        (Some(_), Some(_)) => Err("interrupt is neither an SPI nor a PPI"),
        _ => Err("node has too few interrupts"),
    }
}

/// The trigger in the entry that [`intid_from_dt`] reads.
pub fn trigger_from_dt(dt: &DeviceTree, node: Node, index: usize) -> Result<Trigger> {
    let prop = dt.property(&node, "interrupts").ok_or("node has no interrupts")?;
    match dt.property_value_as_u32_iter(&prop).nth(CELLS_PER_ENTRY * index + 2) {
        Some(RISING_EDGE) => Ok(Trigger::Edge),
        Some(HIGH_LEVEL) => Ok(Trigger::Level),
        Some(_) => Err("interrupt is neither a rising edge nor a high level"),
        None => Err("node has too few interrupts"),
    }
}

/// Find the GIC in the device tree, map it, and enable it with every
/// interrupt disabled but those that [`interrupt_others`] and [`interrupt_cpu`] raise.  Only the
/// CPU interface's first page is mapped, which holds every CPU register used
/// here.
pub fn init(dt: &DeviceTree) -> Result<()> {
    let dist_physrange = find_gic_reg(dt, 0).ok_or("can't find gic distributor")?;
    let cpu_physrange = find_gic_reg(dt, 1).ok_or("can't find gic cpu interface")?;

    let cpu_physrange = PhysRange::with_pa_len(cpu_physrange.start, vm::PageSize::Page4K.size());

    let dist = map_device_register(dist_physrange, vm::PageSize::Page4K)?;
    let cpu = map_device_register(cpu_physrange, vm::PageSize::Page4K)?;

    dist.write32(GICD_CTLR, 0);

    let it_lines_number = (dist.read32(GICD_TYPER) & TYPER_IT_LINES_NUMBER) as usize;
    let num_ids = (32 * (it_lines_number + 1)).min(MAX_IDS);

    for n in 1..num_ids.div_ceil(32) {
        dist.write32(GICD_ICENABLER + 4 * n, !0);
    }

    for n in FIRST_SPI / 4..num_ids.div_ceil(4) {
        dist.write32(GICD_IPRIORITYR + 4 * n, PRIORITY * 0x0101_0101);
    }

    let this_cpu = interface(&dist);
    for n in FIRST_SPI / 4..num_ids.div_ceil(4) {
        dist.write32(GICD_ITARGETSR + 4 * n, this_cpu * 0x0101_0101);
    }

    init_interface(&dist, &cpu, 0);
    dist.write32(GICD_CTLR, CTLR_ENABLE);

    let _ = REGS.set(Regs { dist, cpu, num_ids });
    INTERFACES[cpu_id()].store(this_cpu, Ordering::Relaxed);
    enable(STOP_SGI, |_| ());
    enable(CALL_SGI, |_| ());
    Ok(())
}

/// Set up this CPU's interface, for a CPU other than the one that ran [`init`], and enable the
/// interrupts below [`FIRST_SPI`] that have a handler.
pub fn init_cpu() {
    GIC.with(|()| {
        let Regs { dist, cpu, .. } = regs();
        let handled = (0..FIRST_SPI).filter(|&id| HANDLERS[id].get().is_some());
        init_interface(&dist, &cpu, handled.fold(0, |enabled, id| enabled | 1 << id));
        INTERFACES[cpu_id()].store(interface(&dist), Ordering::Relaxed);
    })
}

/// The bit of this CPU's interface: the targets of its own interrupts, which are only itself
/// (IHI 0048B.b, 4.3.12).  It is 0 on a machine with one CPU.
fn interface<R: Registers>(dist: &R) -> u32 {
    dist.read32(GICD_ITARGETSR) & 0xff
}

/// Set up this CPU's interface, with those of its own interrupts enabled that have their bit
/// in `enabled`.  The registers for IDs below [`FIRST_SPI`] are banked, so each CPU has to set its
/// own.
fn init_interface<R: Registers>(dist: &R, cpu: &R, enabled: u32) {
    dist.write32(GICD_ICENABLER, !0);
    for n in 0..FIRST_SPI / 4 {
        dist.write32(GICD_IPRIORITYR + 4 * n, PRIORITY * 0x0101_0101);
    }
    cpu.write32(GICC_PMR, PRIORITY_MASK_NONE);
    cpu.write32(GICC_CTLR, CTLR_ENABLE);
    dist.write32(GICD_ISENABLER, enabled);
}

/// Enable interrupt `id`, and call `handler` each time it is taken.  One below
/// [`FIRST_SPI`] is enabled on this CPU only, and on each that calls [`init_cpu`] later.
pub fn enable(id: usize, handler: Handler) {
    GIC.with(|()| {
        let regs = regs();
        assert!(id < regs.num_ids, "gic: no interrupt {id}");
        set_handler(id, handler).unwrap_or_else(|err| panic!("gic: interrupt {id}: {err}"));
        regs.dist.write32(GICD_ISENABLER + 4 * (id / 32), 1 << (id % 32));
    })
}

/// Enable shared interrupt `id` as [`enable`] does, for a device that the kernel
/// can do without: an error leaves it disabled.
pub fn try_enable(id: usize, handler: Handler) -> Result<()> {
    GIC.with(|()| {
        let regs = regs_for_new(id)?;
        set_handler(id, handler)?;
        regs.dist.write32_and_wait(GICD_ISENABLER + 4 * (id / 32), 1 << (id % 32));
        Ok(())
    })
}

/// Enable interrupt `id` as an edge-triggered one, as [`enable_as`] does.
pub fn enable_edge(id: usize, handler: Handler) -> Result<()> {
    enable_as(id, Trigger::Edge, handler)
}

/// Enable interrupt `id` with `trigger`, and call `handler` each time it is taken.
/// An edge that is pending from before is dropped.  An error leaves it disabled, for a
/// device that the kernel can do without.
pub fn enable_as(id: usize, trigger: Trigger, handler: Handler) -> Result<()> {
    GIC.with(|()| {
        let regs = regs_for_new(id)?;
        set_trigger(&regs.dist, id, trigger)?;
        set_handler(id, handler)?;
        regs.dist.write32_and_wait(GICD_ISENABLER + 4 * (id / 32), 1 << (id % 32));
        Ok(())
    })
}

/// Disable interrupt `id`, set its trigger and drop an edge that is pending.
///
/// The trigger may change only while the interrupt is disabled (IHI 0048B.b,
/// 4.3.13).  An interrupt that secure firmware keeps in Group 0 reads as
/// priority 0, where [`init`] wrote [`PRIORITY`], and takes no writes.
fn set_trigger<R: Registers>(dist: &R, id: usize, trigger: Trigger) -> Result<()> {
    if dist.read32(GICD_IPRIORITYR + 4 * (id / 4)) >> (8 * (id % 4)) & 0xff == 0 {
        return Err("the firmware keeps the gic interrupt for itself");
    }
    let bit = 1 << (id % 32);
    dist.write32_and_wait(GICD_ICENABLER + 4 * (id / 32), bit);

    let (config, edge) = (GICD_ICFGR + 4 * (id / 16), 0b10 << (2 * (id % 16)));
    let want = if trigger == Trigger::Edge { edge } else { 0 };
    if dist.write32_and_wait(config, dist.read32(config) & !edge | want) & edge != want {
        return Err("the gic interrupt can't have that trigger");
    }
    if trigger == Trigger::Edge {
        dist.write32(GICD_ICPENDR + 4 * (id / 32), bit);
    }
    Ok(())
}

/// Whether interrupt `id` is waiting to be taken.
pub fn is_pending(id: usize) -> bool {
    regs().dist.read32(GICD_ISPENDR + 4 * (id / 32)) & 1 << (id % 32) != 0
}

/// Disable interrupt `id` but keep its handler, for a device whose last
/// interrupt may already be on its way to this CPU.  [`irq`] would panic on one
/// without a handler.
pub fn mask(id: usize) {
    regs().dist.write32_and_wait(GICD_ICENABLER + 4 * (id / 32), 1 << (id % 32));
}

/// Enable the edge-triggered interrupt `id` again, after [`mask`], with the handler that
/// it has kept.  An edge that is pending from before is dropped.
pub fn unmask_edge(id: usize) {
    enable_afresh(&regs().dist, id);
}

fn enable_afresh(dist: &impl Registers, id: usize) {
    let (word, bit) = (4 * (id / 32), 1 << (id % 32));
    dist.write32(GICD_ICPENDR + word, bit);
    dist.write32_and_wait(GICD_ISENABLER + word, bit);
}

/// Handle an IRQ exception: acknowledge the interrupt, call its handler, and signal end of
/// interrupt after it returns.  This takes no lock: the registers are this CPU's own, and the ID
/// that it reads is what leads to the handler, so that is looked up after.
pub fn irq() {
    let cpu = regs().cpu;
    let iar = cpu.read32(GICC_IAR);
    let id = (iar & IAR_INTERRUPT_ID) as usize;
    if id >= MAX_IDS {
        return;
    }
    let Some(handler) = HANDLERS[id].get() else {
        panic!("gic: interrupt {id} has no handler");
    };
    handler(id);
    cpu.write32(GICC_EOIR, iar);
}

/// The SGI of [`interrupt_others`], which Non-secure software may use as it may
/// [`SELFTEST_SGI`].
const STOP_SGI: usize = 1;

/// Interrupt every other CPU, for [`fatal`](crate::fatal).  What the others are to find is
/// written before, and they look at that whenever they take an interrupt, so this one has
/// nothing to do.  A CPU whose interface is off takes none.
///
/// This takes no lock, and does nothing before [`init`].
pub fn interrupt_others() {
    if let Some(regs) = REGS.get() {
        complete_accesses();
        regs.dist.write32(GICD_SGIR, SGIR_TO_OTHERS | STOP_SGI as u32);
    }
}

/// The SGI of [`interrupt_cpu`], also one for Non-secure software.
const CALL_SGI: usize = 2;

/// Interrupt the CPU `cpu`, which has set up its interface, to have it look at what was written
/// before this.  Its handler does nothing, since the way out of any interrupt looks.
///
/// The barrier completes those writes before the SGI is raised.  This takes no lock.
pub fn interrupt_cpu(cpu: usize) {
    complete_accesses();
    regs().dist.write32(GICD_SGIR, call(INTERFACES[cpu].load(Ordering::Relaxed)));
}

/// The value for GICD_SGIR that raises [`CALL_SGI`] at the CPU interfaces `targets`.
fn call(targets: u32) -> u32 {
    targets << SGIR_TARGETS_SHIFT | CALL_SGI as u32
}

/// One of the SGIs reserved for Non-secure software.  Secure firmware may keep
/// IDs 8 to 15 for itself, and this kernel then can't raise them (IHI 0048B.b,
/// 2.2.1).
const SELFTEST_SGI: usize = 0;
const SELFTEST_SPINS: usize = 1_000_000;

static SELFTEST_COUNT: AtomicUsize = AtomicUsize::new(0);

fn selftest_handler(_id: usize) {
    SELFTEST_COUNT.fetch_add(1, Ordering::Relaxed);
}

/// Raise a software-generated interrupt on this CPU and check that its
/// handler runs once.  IRQ must be unmasked.
pub fn selftest() {
    enable(SELFTEST_SGI, selftest_handler);
    regs().dist.write32(GICD_SGIR, SGIR_TO_SELF | SELFTEST_SGI as u32);

    for _ in 0..SELFTEST_SPINS {
        if SELFTEST_COUNT.load(Ordering::Relaxed) != 0 {
            break;
        }
        spin_loop();
    }
    mask(SELFTEST_SGI);

    let count = SELFTEST_COUNT.load(Ordering::Relaxed);
    assert!(count == 1, "gic self-test: handler ran {count} times, expected 1");

    println!("gic: self-test ok");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    /// A distributor with one interrupt, 185, that acts as the GIC does.
    struct Distributor {
        priority: u32,
        enabled: bool,
        pending: bool,
        config: u32,
        can_be_edge: bool,
    }

    impl Distributor {
        /// As the firmware might leave it: level-triggered, enabled and pending.
        fn new() -> Self {
            Self { priority: PRIORITY, enabled: true, pending: true, config: 0, can_be_edge: true }
        }
    }

    struct FakeDistributor(RefCell<Distributor>);

    impl Registers for FakeDistributor {
        fn read32(&self, offset: usize) -> u32 {
            let dist = self.0.borrow();
            match offset {
                0x4b8 => dist.priority << 8,
                0x114 | 0x194 => u32::from(dist.enabled) << 25,
                0xc2c => dist.config,
                _ => panic!("a read of {offset:#x}"),
            }
        }

        fn write32(&self, offset: usize, value: u32) {
            let mut dist = self.0.borrow_mut();
            match (offset, value) {
                (0x194, 0x0200_0000) => dist.enabled = false,
                (0xc2c, _) => {
                    assert!(!dist.enabled, "the trigger changes while enabled");
                    if dist.can_be_edge {
                        dist.config = value;
                    }
                }
                (0x114, 0x0200_0000) => {
                    assert!(!dist.pending, "enabled with an old edge pending");
                    dist.enabled = true;
                }
                (0x294, 0x0200_0000) => {
                    assert_ne!(dist.config & 1 << 19, 0, "cleared before it is an edge");
                    dist.pending = false;
                }
                _ => panic!("a write of {value:#x} to {offset:#x}"),
            }
        }

        fn map(&self, _range: PhysRange) -> Result<Self> {
            Err("nothing to map")
        }
    }

    #[test]
    fn an_edge_is_set_while_disabled_and_what_was_pending_goes() {
        let mut before = Distributor::new();
        before.config = 0x0000_0002;
        let dist = FakeDistributor(RefCell::new(before));
        assert_eq!(set_trigger(&dist, 185, Trigger::Edge), Ok(()));
        let dist = dist.0.into_inner();
        assert_eq!(dist.config, 0x0008_0002);
        assert!(!dist.enabled && !dist.pending);
    }

    #[test]
    fn an_edge_is_enabled_again_without_what_was_pending() {
        let mut masked = Distributor::new();
        (masked.enabled, masked.config) = (false, 0x0008_0000);
        let dist = FakeDistributor(RefCell::new(masked));
        enable_afresh(&dist, 185);
        assert!(dist.0.into_inner().enabled);
    }

    #[test]
    fn a_level_is_set_while_disabled_and_the_others_stay() {
        let before = Distributor { config: 0x0008_0002, ..Distributor::new() };
        let dist = FakeDistributor(RefCell::new(before));
        assert_eq!(set_trigger(&dist, 185, Trigger::Level), Ok(()));
        let dist = dist.0.into_inner();
        assert_eq!(dist.config, 0x0000_0002);
        assert!(!dist.enabled);
    }

    #[test]
    fn an_interrupt_that_cannot_be_an_edge_or_is_not_ours_is_refused() {
        let firmware = Distributor { priority: 0, ..Distributor::new() };
        let dist = FakeDistributor(RefCell::new(firmware));
        assert!(set_trigger(&dist, 185, Trigger::Edge).is_err());
        assert!(dist.0.into_inner().enabled);

        let fixed = Distributor { can_be_edge: false, ..Distributor::new() };
        let dist = FakeDistributor(RefCell::new(fixed));
        assert!(set_trigger(&dist, 185, Trigger::Edge).is_err());
        assert!(!dist.0.into_inner().enabled);
    }

    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");
    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static BCM2712_LIKE_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test4.dtb");
    static TEST5_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test5.dtb");

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn intid_from_dt_turns_entries_into_gic_ids() {
        let dt = DeviceTree::new(RPI4_DTB).unwrap();

        let mini = dt.find_by_path("/soc/serial@7e215040").unwrap();
        assert_eq!(intid_from_dt(&dt, mini, 0).unwrap(), 125);

        let pl011 = dt.find_by_path("/soc/serial@7e201000").unwrap();
        assert_eq!(intid_from_dt(&dt, pl011, 0).unwrap(), 153);
        assert_eq!(trigger_from_dt(&dt, pl011, 0), Ok(Trigger::Level));
        assert!(trigger_from_dt(&dt, pl011, 9).is_err());

        let timer = dt.find_compatible("arm,armv8-timer").next().unwrap();
        assert_eq!(intid_from_dt(&dt, timer, 2).unwrap(), 27);
    }

    #[test]
    fn a_bcm2712_tree_gives_the_gic_above_4g() {
        let dt = DeviceTree::new(BCM2712_LIKE_DTB).unwrap();
        assert_eq!(
            find_gic_reg(&dt, 0).unwrap(),
            PhysRange::with_end(0x10_7fff_9000, 0x10_7fff_a000)
        );
        assert_eq!(
            find_gic_reg(&dt, 1).unwrap(),
            PhysRange::with_end(0x10_7fff_a000, 0x10_7fff_c000)
        );
        assert_eq!(intid_from_dt(&dt, dt.stdout_node().unwrap(), 0).unwrap(), 152);
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn intid_from_dt_rejects_what_it_cannot_read() {
        let dt = DeviceTree::new(RPI4_DTB).unwrap();

        let mini = dt.find_by_path("/soc/serial@7e215040").unwrap();
        assert!(intid_from_dt(&dt, mini, 1).is_err());

        let soc = dt.find_by_path("/soc").unwrap();
        assert!(intid_from_dt(&dt, soc, 0).is_err());
    }

    /// RP1's UART interrupts its own controller, so it has no GIC ID, though
    /// its two cells could be misread as one.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn intid_from_dt_rejects_another_controllers_interrupt() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let serial0 = dt.alias_node("serial0").unwrap();
        assert_eq!(intid_from_dt(&dt, serial0, 0), Err("interrupt is not a gic interrupt"));
    }

    /// A GIC marked disabled is not found.
    #[test]
    fn a_disabled_gic_is_not_found() {
        let dt = DeviceTree::new(TEST5_DTB).unwrap();
        assert!(find_gic_reg(&dt, 0).is_none());
        assert!(find_gic_reg(&dt, 1).is_none());
    }

    /// The stock Pi 500 tree: the GIC and the console's interrupt are above
    /// 4 GiB, and the timer's are per-CPU PPIs.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_pi_500_tree_gives_the_gic_and_the_timer_interrupts() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        assert_eq!(
            find_gic_reg(&dt, 0).unwrap(),
            PhysRange::with_end(0x10_7fff_9000, 0x10_7fff_a000)
        );
        assert_eq!(
            find_gic_reg(&dt, 1).unwrap(),
            PhysRange::with_end(0x10_7fff_a000, 0x10_7fff_c000)
        );
        assert_eq!(intid_from_dt(&dt, dt.stdout_node().unwrap(), 0).unwrap(), 152);

        let timer = dt.find_compatible("arm,armv8-timer").next().unwrap();
        assert_eq!(intid_from_dt(&dt, timer, 0).unwrap(), 29);
        assert_eq!(intid_from_dt(&dt, timer, 1).unwrap(), 30);
        assert_eq!(intid_from_dt(&dt, timer, 2).unwrap(), 27);
    }

    /// A block of registers that keeps what is written to each.
    struct Written(RefCell<std::collections::BTreeMap<usize, u32>>);

    impl Registers for Written {
        fn read32(&self, offset: usize) -> u32 {
            self.0.borrow().get(&offset).copied().unwrap_or(0)
        }

        fn write32(&self, offset: usize, value: u32) {
            self.0.borrow_mut().insert(offset, value);
        }

        fn map(&self, _range: PhysRange) -> Result<Self> {
            Err("nothing to map")
        }
    }

    /// An SGI for one CPU names its interface, and no filter that would send it elsewhere.
    #[test]
    fn a_call_goes_to_one_interface() {
        let dist = Written(RefCell::new([(0x800, 0x0404_0404)].into()));
        assert_eq!(interface(&dist), 0b100);
        assert_eq!(call(interface(&dist)), 0x0004_0002);
        assert_ne!(CALL_SGI, STOP_SGI);
    }

    /// The interface of a CPU is set up through the banked registers alone, so that it
    /// changes nothing of a shared interrupt.
    #[test]
    fn a_cpu_sets_up_its_own_interrupts_only() {
        let [dist, cpu] = [(); 2].map(|_| Written(RefCell::default()));
        init_interface(&dist, &cpu, 1 << 27 | 1 << STOP_SGI);
        let mut expected: std::collections::BTreeMap<_, _> =
            (0x400..0x420).step_by(4).map(|offset| (offset, 0xa0a0_a0a0)).collect();
        expected.extend([(0x180, 0xffff_ffff), (0x100, 0x0800_0002)]);
        assert_eq!(dist.0.into_inner(), expected);
        assert_eq!(cpu.0.into_inner(), [(0, 1), (4, 0xff)].into());
    }
}
