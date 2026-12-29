//! Starting the CPUs that the machine did not boot on.  They take their own ticks, and run
//! processes once CPU 0 [lets them](run_processes).
//!
//! The CPU that boots has number 0.  The others that the device tree names have the numbers
//! after it, in the tree's order.  A number is not an affinity, the value of MPIDR_EL1 by
//! which the tree and the firmware know a CPU.
//!
//! # What a CPU reads before its caches are on
//!
//! A CPU starts with its MMU and caches off, and then reads memory past the caches of the
//! others, where the last write to an address may still be (Arm ARM DDI 0487 N.a, B2.11 and
//! D8.2.12.1).  So CPU 0 cleans all that it reads to the point of coherency before it starts it:
//! the boot code and [`STARTUP`].  It writes nothing until its caches are on.  Page tables are
//! only walked with the caches on, by a walker that is coherent with them.
//!
//! # One that comes too late
//!
//! CPU 0 waits for each for [`START_NS`] and then leaves it out.  It may still come after that,
//! so a CPU must [`arrive`](Arrival::arrive) before it does anything that others can see.  Of
//! that and [`give_up`](Arrival::give_up) only the first succeeds, and one that comes too late
//! stops.  Its stack and its number stay its own.

use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering};

use port::Result;
use port::arch::{cpu_id, idle};
use port::fdt::DeviceTree;
use port::mach::{MAX_CPUS, mach};
use port::mem::{PAGE_SIZE_4K, PhysAddr, VirtRange};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::clean_and_invalidate;
use crate::{fatal, gic, kmem, kstack, pagealloc, psci, timer, trap, vm, watchdog};

/// How long a CPU may take to come.  With [`SELFTEST_NS`] it must leave time for a message
/// before the watchdog resets the board.
const START_NS: u64 = 2_000_000_000;

/// How long the others may take for their self-tests, which run at the same time as CPU 0's.
const SELFTEST_NS: u64 = 10_000_000_000;

/// How many times in a row a CPU's self-test may find the same tick overdue.  It maps a page
/// twice between two looks, and must fail well within [`SELFTEST_NS`].
const OVERDUE_LOOKS: u64 = 1_000_000;

/// The affinity fields of MPIDR_EL1.
const AFFINITY: u64 = 0xff_00ff_ffff;

/// The bit of TCR_EL1 that disables TTBR0 walks.
const TCR_EPD0: u64 = 1 << 7;

/// The size of the branch that each CPU has at `start_others` in l.S.
const START_BRANCH: usize = 8;
const _: () = assert!(MAX_CPUS == 4, "l.S has a branch for each CPU but the first");

/// How the tree says that a CPU is started.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Method {
    Psci,
    /// The CPU looks at this address until it finds one to go to there.
    SpinTable(PhysAddr),
}

/// A CPU of the device tree.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Core {
    affinity: u64,
    method: Result<Method>,
}

/// The enabled CPUs of the device tree but the one with the affinity `here`, in its order.
fn others<'a>(dt: &'a DeviceTree, here: u64) -> impl Iterator<Item = Core> + 'a {
    dt.find_device_type("cpu")
        .filter(|node| dt.node_is_enabled(node))
        .filter_map(|node| {
            let affinity = dt.property_reg_iter(node).next()?.addr;
            let bytes = |name| dt.property_value_bytes(&dt.property(&node, name)?);
            let method = match bytes("enable-method") {
                Some(b"psci\0") => Ok(Method::Psci),
                Some(b"spin-table\0") => spin_table(bytes("cpu-release-addr")),
                Some(_) => Err("its enable-method is not known"),
                None => Err("it has no enable-method"),
            };
            Some(Core { affinity, method })
        })
        .filter(move |core| core.affinity != here)
}

/// The method of a CPU whose `cpu-release-addr` is `addr`.
fn spin_table(addr: Option<&[u8]>) -> Result<Method> {
    let addr = addr.and_then(|bytes| bytes.try_into().ok()).map(u64::from_be_bytes);
    match addr {
        Some(addr) if addr.is_multiple_of(8) => Ok(Method::SpinTable(PhysAddr::new(addr))),
        _ => Err("it has no usable cpu-release-addr"),
    }
}

/// What the code in l.S reads, by offset, with the MMU and the caches off.  Only CPU 0
/// writes it.
#[repr(C, align(64))]
struct Startup {
    ttbr0: AtomicU64,
    ttbr1: AtomicU64,
    tcr: AtomicU64,
    mair: AtomicU64,
    /// The top of the stack of each CPU, by number.
    stacks: [AtomicU64; MAX_CPUS],
}

#[unsafe(export_name = "cpu_startup")]
static STARTUP: Startup = Startup {
    ttbr0: AtomicU64::new(0),
    ttbr1: AtomicU64::new(0),
    tcr: AtomicU64::new(0),
    mair: AtomicU64::new(0),
    stacks: [const { AtomicU64::new(0) }; MAX_CPUS],
};

impl Startup {
    /// Have the other CPUs use the translation registers of this one, but walk TTBR0 until they
    /// are in the higher half.  TTBR0 must still hold boot's identity map.
    fn set_translation(&self) {
        let [ttbr0, ttbr1, tcr, mair] = translation();
        self.ttbr0.store(ttbr0, Ordering::Relaxed);
        self.ttbr1.store(ttbr1, Ordering::Relaxed);
        self.tcr.store(tcr & !TCR_EPD0, Ordering::Relaxed);
        self.mair.store(mair, Ordering::Relaxed);
    }

    /// Whether this CPU translates kernel addresses as set, and no user addresses.
    fn is_in_use(&self) -> bool {
        let [_, ttbr1, tcr, mair] = translation();
        let set = [&self.ttbr1, &self.tcr, &self.mair].map(|value| value.load(Ordering::Relaxed));
        [ttbr1, tcr, mair] == [set[0], set[1] | TCR_EPD0, set[2]]
    }

    fn clean(&self) {
        let start = core::ptr::from_ref(self).expose_provenance();
        clean_and_invalidate(VirtRange::with_len(start, size_of::<Startup>()));
    }
}

const NOT_CALLED: u8 = 0;
const CALLED: u8 = 1;
const GIVEN_UP: u8 = 2;
const HERE: u8 = 3;
const TESTED: u8 = 4;

/// How far the start of one CPU has come.
struct Arrival(AtomicU8);

impl Arrival {
    const fn new() -> Arrival {
        Arrival(AtomicU8::new(NOT_CALLED))
    }

    /// Let the CPU arrive.
    fn call(&self) {
        self.0.store(CALLED, Ordering::Release);
    }

    fn settle(&self, state: u8) -> bool {
        self.0.compare_exchange(CALLED, state, Ordering::AcqRel, Ordering::Acquire).is_ok()
    }

    /// Say that this CPU is here, or return false if it must not run.
    #[must_use]
    fn arrive(&self) -> bool {
        self.settle(HERE)
    }

    /// Keep the CPU from arriving, or return false if it is here.
    #[must_use]
    fn give_up(&self) -> bool {
        self.settle(GIVEN_UP)
    }

    fn is_here(&self) -> bool {
        self.0.load(Ordering::Acquire) >= HERE
    }

    fn is_tested(&self) -> bool {
        self.0.load(Ordering::Acquire) == TESTED
    }
}

static ARRIVALS: [Arrival; MAX_CPUS] = [const { Arrival::new() }; MAX_CPUS];

/// The affinity that the tree gives each CPU that was called, by number.
static AFFINITIES: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];

/// Whether every CPU that will run is here.
static ALL_HERE: AtomicBool = AtomicBool::new(false);

/// Whether the other CPUs may run processes.
static MAY_RUN: AtomicBool = AtomicBool::new(false);

/// SCTLR_EL1 and CPACR_EL1 of CPU 0, which the others must have too.
static CONTROLS: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];

unsafe extern "C" {
    fn start_others();
    safe fn dnr() -> !;
}

/// Start the other CPUs of the device tree, one after another, and test them all.
///
/// Nothing may be mapped uncached after this without regard to the others, which may have a
/// cached translation of any page of memory ([`vm::with_tmp_page`]).
pub fn start(dt: &DeviceTree) {
    watchdog::feed();
    AFFINITIES[0].store(affinity(), Ordering::Relaxed);
    for (control, value) in CONTROLS.iter().zip(controls()) {
        control.store(value, Ordering::Relaxed);
    }
    STARTUP.set_translation();
    STARTUP.stacks[0].store(stack_here(), Ordering::Relaxed);
    clean_and_invalidate(kmem::boot_code());

    let mut count = 1;
    for core in others(dt, affinity()) {
        if count < MAX_CPUS {
            match start_one(count, &core) {
                Ok(()) => println!("cpu {count}: up, affinity {:#x}", core.affinity),
                Err(err) => println!("cpu {count}: left out: {err}"),
            }
        }
        count += 1;
    }
    if count > MAX_CPUS {
        println!("cpus: the device tree names {count}, and only {MAX_CPUS} are used");
    }
    ALL_HERE.store(true, Ordering::Release);
    selftest();
}

/// Have the other CPUs run processes from now on.  All that the first process needs must be
/// set up: the store pairs with the load in [`other_main`], so they see it.
pub fn run_processes() {
    MAY_RUN.store(true, Ordering::Release);
}

/// How many CPUs are here, this one included.
pub fn count() -> usize {
    1 + ARRIVALS.iter().filter(|arrival| arrival.is_here()).count()
}

/// Start the CPU `core` with the number `cpu`, and wait until it is here.  The barrier that ends
/// the cleaning also completes the writes before it, so the CPU finds them.
fn start_one(cpu: usize, core: &Core) -> Result<()> {
    let method = core.method?;
    let arrival = &ARRIVALS[cpu];
    STARTUP.stacks[cpu].store(kstack::alloc()?.top() as u64, Ordering::Relaxed);
    AFFINITIES[cpu].store(core.affinity, Ordering::Relaxed);
    arrival.call();
    STARTUP.clean();

    let entry = (start_others as *const ()).wrapping_byte_add((cpu - 1) * START_BRANCH);
    let entry = kmem::from_ptr_to_physaddr_offset_from_kzero(entry);
    let called = match method {
        Method::Psci => psci::cpu_on(core.affinity, entry),
        Method::SpinTable(addr) => {
            release(addr, entry);
            Ok(())
        }
    };
    if called.is_ok() {
        timer::wait_for(START_NS, &mut || arrival.is_here());
    }
    if arrival.give_up() { Err(called.err().unwrap_or("it did not come in time")) } else { Ok(()) }
}

/// Send the CPU that looks at `addr` to `entry`.  It looks past the caches, so the
/// write is cleaned to memory.  The rest of the line is the firmware's, which wrote it past the
/// caches too, so an old copy of the line is dropped first (Arm ARM DDI 0487 N.a, B2.11).
fn release(addr: PhysAddr, entry: PhysAddr) {
    let page = addr.round_down2(PAGE_SIZE_4K as u64);
    let offset = (addr.addr() - page.addr()) as usize;
    vm::with_tmp_page(page, |page| {
        let slot = page.wrapping_add(offset).cast::<u64>();
        let line = VirtRange::with_len(slot.expose_provenance(), size_of::<u64>());
        clean_and_invalidate(line);
        // SAFETY: the slot is aligned and in the page, which is mapped for this call, and the
        // tree says that it is for this.
        unsafe { slot.write_volatile(entry.addr()) };
        clean_and_invalidate(line);
    });
    // SAFETY: an event only ends the waits for one.
    unsafe { asm!("sev", options(nomem, nostack, preserves_flags)) };
}

/// Where l.S brings the CPU with the number `cpu`, on its stack, with its MMU and caches on, no
/// user addresses, and interrupts masked.
#[unsafe(no_mangle)]
extern "C" fn other_main(cpu: usize) -> ! {
    trap::init_cpu(cpu);
    if !ARRIVALS[cpu].arrive() {
        dnr();
    }
    gic::init_cpu();
    timer::init_cpu();
    fatal::join();
    trap::spllo();

    while !ALL_HERE.load(Ordering::Acquire) {
        idle();
    }
    check_cpu(cpu);
    ARRIVALS[cpu].0.store(TESTED, Ordering::Release);
    while !MAY_RUN.load(Ordering::Acquire) {
        idle();
    }
    port::proc::scheduler()
}

/// This CPU's TTBR0_EL1, TTBR1_EL1, TCR_EL1 and MAIR_EL1.
fn translation() -> [u64; 4] {
    let (ttbr0, ttbr1, tcr, mair): (u64, u64, u64, u64);
    // SAFETY: reading these registers has no side effects.
    unsafe {
        asm!(
            "mrs {}, ttbr0_el1", "mrs {}, ttbr1_el1", "mrs {}, tcr_el1", "mrs {}, mair_el1",
            out(reg) ttbr0, out(reg) ttbr1, out(reg) tcr, out(reg) mair,
            options(nomem, nostack, preserves_flags)
        )
    };
    [ttbr0, ttbr1, tcr, mair]
}

/// This CPU's SCTLR_EL1 and CPACR_EL1.
fn controls() -> [u64; 2] {
    let (sctlr, cpacr): (u64, u64);
    // SAFETY: reading these registers has no side effects.
    unsafe {
        asm!(
            "mrs {}, sctlr_el1", "mrs {}, cpacr_el1", out(reg) sctlr, out(reg) cpacr,
            options(nomem, nostack, preserves_flags)
        )
    };
    [sctlr, cpacr]
}

/// The affinity of this CPU.
fn affinity() -> u64 {
    let mpidr: u64;
    // SAFETY: reading MPIDR_EL1 has no side effects.
    unsafe { asm!("mrs {}, mpidr_el1", out(reg) mpidr, options(nomem, nostack, preserves_flags)) };
    mpidr & AFFINITY
}

/// The top of the stack that this runs on.
fn stack_here() -> u64 {
    let on_stack = 0u8;
    kstack::slot_top_at(core::ptr::from_ref(&on_stack).addr()) as u64
}

/// Check that this CPU, which is to have the number `cpu`, is the one that the tree means by it,
/// has its own [`Mach`](port::mach::Mach), stack and temporary page, translates as the others do,
/// has their count, and takes its ticks, while the others do the same.
fn check_cpu(cpu: usize) {
    assert_eq!((cpu_id(), mach().cpu), (cpu, cpu), "cpus: self-test failed: a wrong number");
    let (here, called) = (affinity(), AFFINITIES[cpu].load(Ordering::Relaxed));
    assert_eq!(here, called, "cpus: self-test failed: another CPU came as cpu {cpu}");
    assert!(STARTUP.is_in_use(), "cpus: self-test failed: cpu {cpu} translates otherwise");
    let expected = [0, 1].map(|control| CONTROLS[control].load(Ordering::Relaxed));
    assert_eq!(controls(), expected, "cpus: self-test failed: cpu {cpu} is set up otherwise");
    let stack = stack_here();
    let owner = STARTUP.stacks.iter().position(|top| top.load(Ordering::Relaxed) == stack);
    assert_eq!(owner, Some(cpu), "cpus: self-test failed: cpu {cpu} has a wrong stack");

    let page = pagealloc::allocate_physpage().expect("there is memory");
    let mut round = cpu;
    timer::check_ticks(OVERDUE_LOOKS, || {
        round += MAX_CPUS;
        timer::check_count_is_shared();
        // SAFETY: the page is this CPU's, and mapped for the length of each call.
        let found = unsafe {
            vm::with_tmp_page(page, |page| page.cast::<usize>().write_volatile(round));
            vm::with_tmp_page(page, |page| page.cast::<usize>().read_volatile())
        };
        assert_eq!(found, round, "cpus: self-test failed: cpu {cpu} read another page");
    });
    pagealloc::free_physpage(page).expect("the page is allocated");
}

/// Check all the CPUs that are here at once.
fn selftest() {
    check_cpu(0);
    let here = || ARRIVALS.iter().enumerate().filter(|(_, arrival)| arrival.is_here());
    timer::wait_for(SELFTEST_NS, &mut || here().all(|(_, arrival)| arrival.is_tested()));
    if let Some((cpu, _)) = here().find(|(_, arrival)| !arrival.is_tested()) {
        panic!("cpus: self-test failed: cpu {cpu} did not finish");
    }
    println!("cpus: self-test ok, {} run", count());
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;
    use std::vec::Vec;

    fn others_of(tree: &[u8], here: u64) -> Vec<(u64, Result<Method>)> {
        let dt = DeviceTree::new(tree).unwrap();
        others(&dt, here).map(|core| (core.affinity, core.method)).collect()
    }

    fn spins_at(addr: u64) -> Result<Method> {
        Ok(Method::SpinTable(PhysAddr::new(addr)))
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_machines_name_their_cpus() {
        let psci = Ok(Method::Psci);
        let virt = others_of(include_bytes!("../../port/lib/test/fdt/test7.dtb"), 0);
        assert_eq!(virt, [(1, psci), (2, psci), (3, psci)]);
        let pi500 = others_of(include_bytes!("../lib/bcm2712-rpi-500.dtb"), 0);
        assert_eq!(pi500, [(0x100, psci), (0x200, psci), (0x300, psci)]);
        let pi4 = others_of(include_bytes!("../lib/bcm2711-rpi-4-b.dtb"), 0);
        assert_eq!(pi4, [(1, spins_at(0xe0)), (2, spins_at(0xe8)), (3, spins_at(0xf0))]);
    }

    /// The numbers go by the order of the enabled CPUs, wherever the one that boots is, so one
    /// that can't be started keeps its place.
    #[test]
    fn cpus_that_cannot_be_started_are_told_apart() {
        let unusable = Err("it has no usable cpu-release-addr");
        let expected = [
            (0x1_0000_0000, Ok(Method::Psci)),
            (0x100, Ok(Method::Psci)),
            (0x1_0000, Err("its enable-method is not known")),
            (0x1_0001, Err("it has no enable-method")),
            (0x1_0002, spins_at(0x1_0000_01f8)),
            (0x1_0003, unusable),
            (0x1_0004, unusable),
            (0x1_0005, unusable),
        ];
        let tree = include_bytes!("../../port/lib/test/fdt/test8.dtb");
        assert_eq!(others_of(tree, 0), expected);
        assert_eq!(others_of(tree, 0x100).len(), expected.len());
        assert!(others_of(include_bytes!("../../port/lib/test/fdt/test5.dtb"), 0).is_empty());
    }

    /// A CPU that comes just as it is given up either runs or is left out, and both agree.
    #[test]
    fn a_late_cpu_runs_only_if_it_is_waited_for() {
        assert!(!Arrival::new().arrive());
        let late = Arrival::new();
        late.call();
        assert!(late.give_up() && !late.arrive() && !late.is_here());
        for _ in 0..1000 {
            let arrival = Arrival::new();
            arrival.call();
            assert!(!arrival.is_here());
            let start = Barrier::new(2);
            let (runs, given_up) = std::thread::scope(|scope| {
                let cpu = scope.spawn(|| {
                    start.wait();
                    arrival.arrive()
                });
                start.wait();
                let given_up = arrival.give_up();
                (cpu.join().unwrap(), given_up)
            });
            assert_ne!(runs, given_up);
            assert_eq!(arrival.is_here(), runs);
            assert!(!arrival.arrive() && !arrival.give_up());
        }
    }

    /// l.S finds what it reads by these offsets.
    #[test]
    fn the_startup_block_is_laid_out_as_the_boot_code_reads_it() {
        use core::mem::offset_of;
        assert_eq!((offset_of!(Startup, ttbr0), offset_of!(Startup, ttbr1)), (0, 8));
        assert_eq!((offset_of!(Startup, tcr), offset_of!(Startup, mair)), (16, 24));
        assert_eq!(offset_of!(Startup, stacks), 32);
    }
}
