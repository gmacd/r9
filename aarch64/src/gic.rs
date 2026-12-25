//! Driver for the GICv2 interrupt controller (Arm IHI 0048B.b).
//!
//! Only the boot CPU's interface is initialised, and every interrupt has the
//! same priority, so interrupts don't nest.

use core::hint::spin_loop;
use core::sync::atomic::{AtomicUsize, Ordering};

use port::Result;
use port::fdt::DeviceTree;
use port::mcslock::{Lock, LockNode};
use port::mem::{PhysRange, VirtRange};
use port::println;

use crate::deviceutil::map_device_register;
use crate::io::{read_reg, write_reg};
use crate::trap::{splhi, splx};
use crate::vm;

const GICD_CTLR: usize = 0x000;
const GICD_TYPER: usize = 0x004;
const GICD_ISENABLER: usize = 0x100;
const GICD_ICENABLER: usize = 0x180;
const GICD_IPRIORITYR: usize = 0x400;
const GICD_ITARGETSR: usize = 0x800;
const GICD_SGIR: usize = 0xf00;

const GICC_CTLR: usize = 0x00;
const GICC_PMR: usize = 0x04;
const GICC_IAR: usize = 0x0c;

/// The value written to GICC_EOIR must be the one read from GICC_IAR
/// (IHI 0048B.b, 4.4.5).
const GICC_EOIR: usize = 0x10;

/// Bit 0 of GICD_CTLR and of GICC_CTLR enables the interrupts this kernel can
/// see.  This assumes a GIC that delivers Group 0 interrupts to this Non-secure
/// EL1 kernel as-is, as QEMU's gic-400 does; Security-Extensions GICs need group configuration.
const CTLR_ENABLE: u32 = 1;

/// GICD_TYPER.ITLinesNumber (IHI 0048B.b, 4.3.2)
const TYPER_IT_LINES_NUMBER: u32 = 0x1f;

/// GICC_IAR's interrupt ID field (IHI 0048B.b, 4.4.4)
const IAR_INTERRUPT_ID: u32 = 0x3ff;

/// GICD_SGIR.TargetListFilter value that forwards the SGI only to the CPU
/// that wrote it (IHI 0048B.b, 4.3.15).
const SGIR_TO_SELF: u32 = 0b10 << 24;

/// Interrupt IDs run from 0 to 1019.  IDs 1020-1023 are reserved, and are
/// what GICC_IAR returns for a spurious interrupt (IHI 0048B.b, 3.2.5).
const MAX_IDS: usize = 1020;

/// IDs 0-15 are SGIs and 16-31 are PPIs.  Both are per-CPU, and their
/// targets are read-only, reading as this CPU's own (IHI 0048B.b, 4.3.12).
const FIRST_SPI: usize = 32;

/// The priority given to every interrupt.  A lower value is a higher
/// priority, and so it must be numerically lower than the GICC_PMR mask.
const PRIORITY: u32 = 0xa0;

/// GICC_PMR value that lets every priority through (IHI 0048B.b, 4.4.2).
const PRIORITY_MASK_NONE: u32 = 0xff;

pub type Handler = fn();

#[derive(Clone, Copy)]
struct Regs {
    dist: VirtRange,
    cpu: VirtRange,
    num_ids: usize,
}

struct Gic {
    regs: Option<Regs>,
    handlers: [Option<Handler>; MAX_IDS],
}

static GIC: Lock<Gic> = Lock::new("gic", Gic { regs: None, handlers: [None; MAX_IDS] });

/// Call `f` with the GIC state locked.  IRQ is masked while the lock is held,
/// because `irq` takes the same lock.
fn with_gic<R>(f: impl FnOnce(&mut Gic) -> R) -> R {
    let status = splhi();
    let node = LockNode::new();
    let result = f(&mut GIC.lock(&node));
    splx(status);
    result
}

fn regs() -> Regs {
    with_gic(|gic| gic.regs).expect("gic: not initialised")
}

/// Find the GIC in the device tree, map it, and enable it with every
/// interrupt disabled.  Only the CPU interface's first page is mapped, which
/// holds every CPU register used here.
pub fn init(dt: &DeviceTree) -> Result<()> {
    let node = dt.find_compatible("arm,gic-400").next().ok_or("can't find gic")?;
    let mut reg_iter = dt
        .property_translated_reg_iter(node)
        .map(|reg| reg.regblock().map(|regblock| PhysRange::from(&regblock)));
    let dist_physrange = reg_iter.next().flatten().ok_or("can't find gic distributor")?;
    let cpu_physrange = reg_iter.next().flatten().ok_or("can't find gic cpu interface")?;

    let cpu_physrange = PhysRange::with_pa_len(cpu_physrange.start, vm::PageSize::Page4K.size());

    let dist = map_device_register(dist_physrange, vm::PageSize::Page4K)?;
    let cpu = map_device_register(cpu_physrange, vm::PageSize::Page4K)?;

    write_reg(dist, GICD_CTLR, 0);

    let it_lines_number = (read_reg(dist, GICD_TYPER) & TYPER_IT_LINES_NUMBER) as usize;
    let num_ids = (32 * (it_lines_number + 1)).min(MAX_IDS);

    for n in 0..num_ids.div_ceil(32) {
        write_reg(dist, GICD_ICENABLER + 4 * n, !0);
    }

    for n in 0..num_ids.div_ceil(4) {
        write_reg(dist, GICD_IPRIORITYR + 4 * n, PRIORITY * 0x0101_0101);
    }

    let this_cpu = read_reg(dist, GICD_ITARGETSR) & 0xff;
    for n in FIRST_SPI / 4..num_ids.div_ceil(4) {
        write_reg(dist, GICD_ITARGETSR + 4 * n, this_cpu * 0x0101_0101);
    }

    write_reg(cpu, GICC_PMR, PRIORITY_MASK_NONE);
    write_reg(cpu, GICC_CTLR, CTLR_ENABLE);
    write_reg(dist, GICD_CTLR, CTLR_ENABLE);

    with_gic(|gic| gic.regs = Some(Regs { dist, cpu, num_ids }));
    Ok(())
}

/// Enable interrupt `id`, and call `handler` each time it is taken.
pub fn enable(id: usize, handler: Handler) {
    with_gic(|gic| {
        let regs = gic.regs.expect("gic: not initialised");
        assert!(id < regs.num_ids, "gic: no interrupt {id}");
        assert!(gic.handlers[id].is_none(), "gic: interrupt {id} already has a handler");
        gic.handlers[id] = Some(handler);
        write_reg(regs.dist, GICD_ISENABLER + 4 * (id / 32), 1 << (id % 32));
    })
}

/// Disable interrupt `id` and forget its handler.
pub fn disable(id: usize) {
    with_gic(|gic| {
        let regs = gic.regs.expect("gic: not initialised");
        assert!(id < regs.num_ids, "gic: no interrupt {id}");
        write_reg(regs.dist, GICD_ICENABLER + 4 * (id / 32), 1 << (id % 32));
        gic.handlers[id] = None;
    })
}

/// Handle an IRQ exception: acknowledge the interrupt, call its handler with
/// the GIC lock released, and signal end of interrupt after it returns.
pub fn irq() {
    let ack = with_gic(|gic| {
        let cpu = gic.regs.expect("gic: not initialised").cpu;

        let iar = read_reg(cpu, GICC_IAR);
        let id = (iar & IAR_INTERRUPT_ID) as usize;
        if id >= MAX_IDS {
            return None;
        }

        let Some(handler) = gic.handlers[id] else {
            panic!("gic: interrupt {id} has no handler");
        };
        Some((cpu, iar, handler))
    });

    if let Some((cpu, iar, handler)) = ack {
        handler();
        write_reg(cpu, GICC_EOIR, iar);
    }
}

const SELFTEST_SGI: usize = 15;
const SELFTEST_SPINS: usize = 1_000_000;

static SELFTEST_COUNT: AtomicUsize = AtomicUsize::new(0);

fn selftest_handler() {
    SELFTEST_COUNT.fetch_add(1, Ordering::Relaxed);
}

/// Raise a software-generated interrupt on this CPU and check that its
/// handler runs once.  IRQ must be unmasked.
pub fn selftest() {
    enable(SELFTEST_SGI, selftest_handler);
    write_reg(regs().dist, GICD_SGIR, SGIR_TO_SELF | SELFTEST_SGI as u32);

    for _ in 0..SELFTEST_SPINS {
        if SELFTEST_COUNT.load(Ordering::Relaxed) != 0 {
            break;
        }
        spin_loop();
    }
    disable(SELFTEST_SGI);

    let count = SELFTEST_COUNT.load(Ordering::Relaxed);
    assert!(count == 1, "gic self-test: handler ran {count} times, expected 1");

    println!("gic: self-test ok");
}
