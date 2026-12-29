#![allow(clippy::too_many_arguments)]
#![allow(clippy::upper_case_acronyms)]
#![allow(internal_features)]
#![cfg_attr(not(any(test)), no_std)]
#![cfg_attr(not(test), no_main)]
#![cfg_attr(not(test), feature(alloc_error_handler))]
#![cfg_attr(not(test), feature(fn_align))]
#![feature(sync_unsafe_cell)]
#![forbid(unsafe_op_in_unsafe_fn)]

mod allocator;
mod aspace;
mod bootfiles;
mod console;
mod devcons;
mod deviceutil;
mod display;
mod ecam;
mod emmc;
mod fp;
mod gic;
mod hdmi;
mod io;
mod kmem;
mod kstack;
mod mailbox;
mod mip;
mod pagealloc;
mod param;
mod pcie;
mod pre_mmu;
mod psci;
mod ramfb;
mod reg;
mod registers;
mod rp1;
mod rtc;
mod sched;
mod screen;
mod swtch;
mod timer;
mod trap;
mod uartmini;
mod uartpl011;
mod usb;
mod v2m;
mod virtio;
mod vm;
mod vmdebug;
mod watchdog;

extern crate alloc;

use core::fmt;

use param::KZERO;
use port::fdt::DeviceTree;
use port::mem::{PhysAddr, PhysRange};
use port::println;
use reg::midr_el1::MidrEl1;

use crate::kmem::{
    boottext_physrange, bss_physrange, data_physrange, earlyvm_pages_physrange, load_offset,
    rodata_physrange, rwdata_physrange, text_physrange, total_kernel_physrange,
};
use crate::vm::PageSize;

#[cfg(not(test))]
core::arch::global_asm!(include_str!("l.S"));

fn print_memory_range(name: &str, range: PhysRange) {
    let size = range.size();
    println!("  {name}{range} ({size:#x})");
}

fn print_binary_sections() {
    println!("Binary sections:");
    print_memory_range("boottext:\t", boottext_physrange());
    print_memory_range("text:\t\t", text_physrange());
    print_memory_range("rodata:\t", rodata_physrange());
    print_memory_range("data:\t\t", data_physrange());
    print_memory_range("bss:\t\t", bss_physrange());
    print_memory_range("earlypages:\t", earlyvm_pages_physrange());
    print_memory_range("total:\t", total_kernel_physrange());
}

fn print_memory_info() {
    println!("Memory usage:");
    let (used, total) = pagealloc::usage_bytes();
    println!("  Used:\t\t{used:#016x}");
    println!("  Total:\t{total:#016x}");
}

// https://github.com/raspberrypi/documentation/blob/develop/documentation/asciidoc/computers/raspberry-pi/revision-codes.adoc
fn pi_name(board_revision: u32) -> &'static str {
    match board_revision {
        0xa21041 => "Raspberry Pi 2B",
        0xa02082 => "Raspberry Pi 3B",
        0xb03115 => "Raspberry Pi 4B",
        0xa220a0 => "Raspberry Compute Module 3",
        0xe04190 => "Raspberry Pi 500+",
        _ => "Unrecognised",
    }
}

/// Print one line of board information, or why the firmware didn't give it.
fn print_board_value(name: &str, value: Result<impl fmt::Display, mailbox::Error>) {
    match value {
        Ok(value) => println!("  {name}:\t{value}"),
        Err(err) => println!("  {name}:\tunavailable: {err}"),
    }
}

fn print_board_info() {
    println!("Board information:");
    let board_revision = mailbox::get_board_revision();
    print_board_value("Board Name", board_revision.map(pi_name));
    let hex = |value| fmt::from_fn(move |f| write!(f, "{value:#010x}"));
    print_board_value("Board Rev", board_revision.map(hex));
    let serial = mailbox::get_board_serial();
    print_board_value("Serial Num", serial.map(|n| fmt::from_fn(move |f| write!(f, "{n:#018x}"))));
    print_board_value("MAC Address", mailbox::get_board_macaddr());
    print_board_value("Firmware Rev", mailbox::get_firmware_revision().map(hex));
}

/// dtb_va is the virtual address of the DTB structure, mapped at KZERO plus
/// the physical address minus the load offset.  Its physical address is
/// dtb_va-KZERO plus the load offset.
#[unsafe(no_mangle)]
pub extern "C" fn main9(dtb_va: usize) {
    trap::init_cpu();
    devcons::register_early_console();
    println!("main9: started");

    trap::init();

    // Parse the DTB before we set up memory so we can correctly map it
    let dt = unsafe { DeviceTree::from_usize(dtb_va).unwrap() };
    let dtb_physrange = PhysRange::with_pa_len(
        PhysAddr::new((dtb_va - KZERO) as u64 + load_offset() as u64),
        dt.size(),
    );

    // Set up page allocator
    let mut physranges = [
        dtb_physrange.round(PageSize::Page4K.size()),
        boottext_physrange().span_with(text_physrange()),
        rodata_physrange(),
        rwdata_physrange(),
    ];
    physranges.sort_by_key(|a| a.start);
    if let Err(err) = pagealloc::init_page_allocator(&dt, physranges.into_iter()) {
        panic!("error:Couldn't mark unused pages as free: err: {:?}", err);
    }

    let stack = match kstack::alloc() {
        Ok(stack) => stack,
        Err(err) => panic!("error:Couldn't allocate a kernel stack: {err}"),
    };
    let stack_top = stack.top();
    // SAFETY: stack_top is the top of a freshly mapped, writable 16 KiB
    // stack, and boot_main never returns.
    unsafe { kstack::enter(stack_top, dtb_va, boot_main) };
}

/// The rest of boot, running on the kernel stack `main9` moved onto.  It
/// never returns.  It re-parses the DTB at `dtb_va` for the drivers.
extern "C" fn boot_main(dtb_va: usize) -> ! {
    let dt = unsafe { DeviceTree::from_usize(dtb_va).unwrap() };

    psci::init(&dt);
    watchdog::init(&dt);
    let mut rp1 = pcie::init(&dt);
    devcons::init(&dt, rp1.as_ref());
    if let Some(rp1) = &rp1 {
        pcie::serve(rp1);
    }
    mailbox::init(&dt);

    if let Err(err) = gic::init(&dt) {
        panic!("error:Couldn't initialise the GIC: {err}");
    }
    devcons::start(&dt);
    trap::spllo();
    gic::selftest();

    if let Err(err) = timer::init(&dt) {
        panic!("error:Couldn't initialise the timer: {err}");
    }
    timer::selftest();
    screen::init(&dt);
    let usb_controllers = usb::init(&dt, rp1.as_mut());
    if let Some(rp1) = rp1
        && let Err(msg) = rp1::init(&dt, rp1)
    {
        println!("rp1: no interrupts, and no memory for its devices: {msg}");
    }
    devcons::start_behind_rp1(&dt);
    rp1::selftest(&dt);
    usb::start_in_rp1(&dt, usb_controllers);
    watchdog::start();
    rtc::init(&dt);
    virtio::init(&dt);
    ecam::init(&dt);
    usb::init_pci();
    emmc::init(&dt);
    hdmi::init(&dt);

    println!();
    println!("r9 from the Internet");
    println!("DTB found at: {:#x}", dtb_va);
    println!("midr_el1: {:?}", MidrEl1::read());

    print_binary_sections();

    if mailbox::present() {
        print_board_info();
    }
    print_memory_info();

    println!("console: ready");

    port::devroot::set_boot(bootfiles::BOOT);

    port::proc::kproc("boot", boot_process, 0);

    port::proc::scheduler()
}

/// The first kernel process: run the self-tests, then load `init` from the
/// boot archive, which keeps a shell on the console, and wait for it to
/// exit.  [`boot_main`] creates it and becomes the scheduler.
fn boot_process(_arg: usize) {
    scheduler_selftest();
    sleep_selftest();
    qlock_selftest();
    preempt_selftest();
    addrspace_selftest();
    user_selftest();
    usb::test();
    boot_init();
}

/// The descriptor group init starts with: descriptors 0, 1 and 2, the
/// three opens of `/dev/cons` the kernel makes for it, so it reads the
/// console on 0 and writes it on 1 and 2.
fn init_fds() -> alloc::sync::Arc<port::fd::FdGroup> {
    let ns = port::namespace::boot().expect("there is memory");
    let open_cons = |mode: u64| {
        let chan = port::namespace::lookup(&ns, b"/dev/cons", true).expect("the console walks");
        port::dev::open(chan, mode).expect("the console opens")
    };
    alloc::sync::Arc::new(port::fd::FdGroup::with_std(
        open_cons(port::syscall::OREAD),
        open_cons(port::syscall::OWRITE),
        open_cons(port::syscall::OWRITE),
    ))
}

/// The message init exits with when a shell asked it to stop.
const INIT_OK: &str = "init: halt";

/// Load the `bin/init` entry of the boot archive as a user process with
/// the console as its descriptors 0, 1 and 2 and the one argument `init`,
/// wait for it to exit, and print the message it exited with: the reason
/// the process table keeps for it.  When that is [`INIT_OK`], the used bytes
/// of the page allocator and of the kernel heap must have returned to where
/// they began: init ends every other process before it exits so, and one that
/// leaks a page of its fork, or a reference that keeps a Chan, a descriptor
/// group or a name-space group on the heap, fails the boot check.  The last line
/// printed says that they have.  An init
/// that ended in any other way, killed or by a failed check, may leave
/// children and files behind, so then the one line `init died: <reason>` is
/// all there is.
///
/// This is not inlined, because what it loads is large for the caller's stack frame.
#[inline(never)]
fn boot_init() {
    let start_used = pagealloc::usage_bytes().0;
    let start_heap = allocator::used_bytes();
    let image = bootfiles::BOOT;
    let init = (0..port::bootfs::count(image).unwrap_or(0))
        .filter_map(|i| port::bootfs::entry(image, i))
        .find(|(path, _)| *path == b"bin/init")
        .map(|(_, data)| data);
    let Some(init) = init else {
        panic!("init: the boot archive holds no bin/init");
    };
    let loaded = match port::proc::load_image(&init, &[b"init"]) {
        Ok(loaded) => loaded,
        Err(err) => panic!("init: cannot load: {err}"),
    };
    let (entry, sp, argc, argv) = (loaded.entry, loaded.sp, loaded.argc, loaded.argv);
    let pid = port::proc::uproc_args(
        "init",
        loaded.aspace,
        loaded.segments,
        entry,
        sp,
        Some(init_fds()),
        Some((argc, argv)),
    );
    let reason = match port::proc::wait(pid) {
        Ok((_pid, reason)) => reason,
        Err(err) => panic!("init: cannot wait: {err}"),
    };
    if reason.as_str() != INIT_OK {
        println!("init died: {}", reason.as_str());
        usb::let_all_go();
        usb::stop(usb::End::Idle);
        return;
    }
    println!("init: exited: {}", reason.as_str());
    usb::check_all_let_go();
    usb::stop(usb::End::Idle);
    assert_eq!(
        pagealloc::usage_bytes().0,
        start_used,
        "init: used bytes did not return to {start_used:#x}"
    );
    assert_eq!(
        allocator::used_bytes(),
        start_heap,
        "init: heap bytes did not return to {start_heap:#x}"
    );
    println!("init: all memory was given back");
}

/// The scheduler self-test's shared state: the buffer the two letter
/// processes fill.
struct Selftest {
    buf: [u8; SELFTEST_LEN],
    len: usize,
}

/// The buffer the two letter processes fill: each appends its letter three
/// times, so the result is six bytes.
const SELFTEST_LEN: usize = 6;

static SELFTEST: port::mcslock::IrqLock<Selftest> =
    port::mcslock::IrqLock::new("selftest", Selftest { buf: [0; SELFTEST_LEN], len: 0 });

/// The scheduler self-test: two letter processes each append their letter
/// three times, yielding between, then exit; the caller waits by yielding
/// until both are dead and prints `sched: self-test ok` if the buffer holds
/// three `a`s and three `b`s, else panics.  Preemption lets the two
/// processes run in any interleave, so the letters need not alternate; each
/// append is atomic under the buffer's lock and each process appends its
/// letter three times, so three of each letter in any order is what
/// preemption guarantees.
fn scheduler_selftest() {
    let pid_a = port::proc::kproc("a", selftest_letter, b'a' as usize);
    let pid_b = port::proc::kproc("b", selftest_letter, b'b' as usize);
    while !port::proc::is_dead(pid_a) || !port::proc::is_dead(pid_b) {
        port::proc::yield_now();
    }

    let (mut a_count, mut b_count) = (0usize, 0usize);
    SELFTEST.with(|selftest| {
        for &byte in &selftest.buf[..selftest.len] {
            match byte {
                b'a' => a_count += 1,
                b'b' => b_count += 1,
                _ => {}
            }
        }
    });
    let ok = a_count == 3 && b_count == 3;
    if !ok {
        let mut filled = [0u8; SELFTEST_LEN];
        let filled_len = SELFTEST.with(|selftest| {
            let len = selftest.len.min(SELFTEST_LEN);
            filled[..len].copy_from_slice(&selftest.buf[..len]);
            len
        });
        let filled = core::str::from_utf8(&filled[..filled_len]).unwrap_or("<invalid utf-8>");
        panic!("sched: self-test failed: buffer is {filled:?}, not three a's and three b's");
    }
    println!("sched: self-test ok");
}

/// Append `arg` as a byte to the shared buffer three times, yielding between
/// appends, then return so the process exits.
fn selftest_letter(arg: usize) {
    for _ in 0..3 {
        SELFTEST.with(|selftest| {
            selftest.buf[selftest.len] = arg as u8;
            selftest.len += 1;
        });
        port::proc::yield_now();
    }
}

/// The sleep self-test's sleep point and the flag the waker raises before
/// it wakes the sleeper.
static SLEEP_RENDEZ: port::sleep::Rendez = port::sleep::Rendez::new();
static SLEEP_WAKED: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// The sleep self-test: the caller sleeps on a [`port::sleep::Rendez`]
/// until the waker process wakes it, then checks that a timed sleep waits at least
/// the time it was asked for, and prints `sleep: self-test ok`.
fn sleep_selftest() {
    let waker = port::proc::kproc("waker", selftest_waker, 0);

    SLEEP_RENDEZ.sleep_uninterrupted(|| SLEEP_WAKED.load(core::sync::atomic::Ordering::Relaxed));

    while !port::proc::is_dead(waker) {
        port::proc::yield_now();
    }

    let start = timer::monotonic_ns();
    port::sleep::sleep_ms_uninterrupted(50);
    let slept = timer::monotonic_ns().wrapping_sub(start);
    assert!(
        slept + timer::tick_period_ns() >= 50_000_000,
        "sleep: self-test failed: sleep_ms(50) took {slept} ns"
    );

    println!("sleep: self-test ok");
}

/// The sleep self-test's waker: wait until the caller sleeps on the
/// rendez, raise the flag its condition tests, and wake it, then return so
/// the process exits.
fn selftest_waker(_arg: usize) {
    while !SLEEP_RENDEZ.is_sleeping() {
        port::proc::yield_now();
    }
    SLEEP_WAKED.store(true, core::sync::atomic::Ordering::Relaxed);
    SLEEP_RENDEZ.wakeup();
}

/// The qlock self-test's lock over the counter the two processes share.
static QLOCK_TEST: port::qlock::QLock<usize> = port::qlock::QLock::new(0);

/// The number of times each qlock self-test process increments the counter.
const QLOCK_INCREMENTS: usize = 3;

/// The qlock self-test: two processes each increment the counter a qlock
/// guards, one of them holding the lock across a timed sleep,
/// and the caller checks the counter reached twice the number of increments,
/// then prints `qlock: self-test ok`.
fn qlock_selftest() {
    let holder = port::proc::kproc("holder", selftest_qlock_holder, 0);
    let contender = port::proc::kproc("contender", selftest_qlock_contender, 0);

    while !port::proc::is_dead(holder) || !port::proc::is_dead(contender) {
        port::proc::yield_now();
    }

    let count = QLOCK_TEST.with(|count| *count);
    assert!(
        count == 2 * QLOCK_INCREMENTS,
        "qlock: self-test failed: counter is {count}, expected {}",
        2 * QLOCK_INCREMENTS
    );
    println!("qlock: self-test ok");
}

/// The qlock self-test's holder: take the lock, sleep across it while
/// holding it, and increment the counter under it.
fn selftest_qlock_holder(_arg: usize) {
    QLOCK_TEST.with(|count| {
        port::sleep::sleep_ms_uninterrupted(20);
        *count += QLOCK_INCREMENTS;
    });
}

/// The qlock self-test's contender: increment the counter under the lock,
/// queuing behind the holder if it is still held.
fn selftest_qlock_contender(_arg: usize) {
    QLOCK_TEST.with(|count| {
        *count += QLOCK_INCREMENTS;
    });
}

/// The preempt self-test's flag: the process started after the spinner
/// raises it, and the spinner, which never yields, watches for it.
static PREEMPT_FLAG: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// The preempt self-test's record that the spinner saw the flag.
static PREEMPT_SPUN: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// How long the preempt self-test's spinner waits for the flag, in
/// nanoseconds.
const PREEMPT_BUDGET: u64 = 500_000_000;

/// The preempt self-test: a process spins in a loop that never yields
/// while another, started after it, sets a flag; the spinner sees the flag
/// within 500 ms by [`timer::monotonic_ns`], else panics.  The waker runs
/// only because the tick's reschedule mark preempts the spinner, so the
/// test passes only with preemption working, and prints `preempt:
/// self-test ok`.
fn preempt_selftest() {
    let spinner = port::proc::kproc("spinner", selftest_spin, 0);
    let waker = port::proc::kproc("waker", selftest_flag, 0);

    while !port::proc::is_dead(spinner) || !port::proc::is_dead(waker) {
        port::proc::yield_now();
    }

    assert!(
        PREEMPT_SPUN.load(core::sync::atomic::Ordering::Relaxed),
        "preempt: self-test failed: spinner never saw the flag"
    );
    println!("preempt: self-test ok");
}

/// The preempt self-test's spinner: spin without yielding until the flag
/// is raised, panicking if the budget runs out first, then record that it
/// saw the flag and return so the process exits.
fn selftest_spin(_arg: usize) {
    let start = timer::monotonic_ns();
    while !PREEMPT_FLAG.load(core::sync::atomic::Ordering::Relaxed) {
        if timer::monotonic_ns().wrapping_sub(start) > PREEMPT_BUDGET {
            panic!("preempt: self-test failed: spinner did not see the flag within 500 ms");
        }
        core::hint::spin_loop();
    }
    PREEMPT_SPUN.store(true, core::sync::atomic::Ordering::Relaxed);
}

/// The preempt self-test's waker: raise the flag the spinner watches, then
/// return so the process exits.
fn selftest_flag(_arg: usize) {
    PREEMPT_FLAG.store(true, core::sync::atomic::Ordering::Relaxed);
}

/// The user address the addrspace self-test maps one page at in each of its
/// two address spaces.
const ADDRSPACE_VA: usize = port::segment::UZERO;

/// The addrspace self-test: a kernel process makes two address spaces, maps a
/// page at the same user address in each, writes a different value through
/// each after switching to it, reads both back, frees both, and checks the
/// page allocator's used bytes returned to where they began, then prints
/// `addrspace: self-test ok`.  Interrupts stay masked across the switches and
/// the accesses, as the scheduler keeps them masked across a switch, so nothing
/// runs under another space's table halfway through.
fn addrspace_selftest() {
    let start_used = pagealloc::usage_bytes().0;

    let Some(space_a) = port::arch::aspace_make() else {
        panic!("addrspace: self-test failed: cannot make the first address space");
    };
    let Some(space_b) = port::arch::aspace_make() else {
        panic!("addrspace: self-test failed: cannot make the second address space");
    };
    let perms = port::segment::Perms::of(port::segment::Kind::Data);
    assert!(
        port::arch::aspace_map(space_a, ADDRSPACE_VA, port::mem::PAGE_SIZE_4K, perms),
        "addrspace: self-test failed: cannot map the page in the first space"
    );
    assert!(
        port::arch::aspace_map(space_b, ADDRSPACE_VA, port::mem::PAGE_SIZE_4K, perms),
        "addrspace: self-test failed: cannot map the page in the second space"
    );

    let status = port::arch::splhi();
    // SAFETY: interrupts are masked, so no context switch runs under another
    // space's table; each aspace_switch loads that space's root table, and
    // ADDRSPACE_VA is mapped read-write in it, so the volatile accesses below
    // reach that space's page and nowhere else.
    let (from_a, from_b) = unsafe {
        port::arch::aspace_switch(space_a);
        (ADDRSPACE_VA as *mut u8).write_volatile(b'a');
        port::arch::aspace_switch(space_b);
        (ADDRSPACE_VA as *mut u8).write_volatile(b'b');

        port::arch::aspace_switch(space_a);
        let from_a = (ADDRSPACE_VA as *const u8).read_volatile();
        port::arch::aspace_switch(space_b);
        let from_b = (ADDRSPACE_VA as *const u8).read_volatile();

        (from_a, from_b)
    };
    port::arch::splx(status);

    port::arch::aspace_free(space_a);
    port::arch::aspace_free(space_b);

    assert_eq!(from_a, b'a', "addrspace: self-test failed: first space reads {from_a:#x}, not 'a'");
    assert_eq!(
        from_b, b'b',
        "addrspace: self-test failed: second space reads {from_b:#x}, not 'b'"
    );
    assert_eq!(
        pagealloc::usage_bytes().0,
        start_used,
        "addrspace: self-test failed: used bytes did not return to {start_used:#x}"
    );
    println!("addrspace: self-test ok");
}

/// The user address the user self-test places each process's text at.
const USER_TEXT_VA: usize = port::segment::UZERO;

/// The user address the user self-test places the exits message's data
/// segment at, right above the text page.
const USER_DATA_VA: usize = USER_TEXT_VA + port::mem::PAGE_SIZE_4K;

/// The message the user self-test's `exits` process carries in its data
/// segment: the parent collects exactly these bytes.
const EXIT_MSG: &[u8] = b"exits: hello from user";

/// The user self-test's spinner: a branch to itself, spinning forever in EL0.
const USER_CODE_SPIN: &[u8] = &[0x00, 0x00, 0x00, 0x14];

/// The user self-test's `exits` with a message: `mov x0, #0x1fea`,
/// `movk x0, #1, lsl #16`, `mov x1, #22` then `svc #0`.  The registers enter cleared, so x8
/// holds the `exits` number, x0 the message's address in the data
/// segment, where it ends at the segment's last byte, and x1 its length.
const USER_CODE_EXIT_OK: &[u8] = &[
    0x40, 0xfd, 0x83, 0xd2, 0x20, 0x00, 0xa0, 0xf2, 0xc1, 0x02, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4,
];

/// The user self-test's `exits` with a bad pointer: `mov x0, #0x90000`
/// then `mov x1, #1` then `svc #0`.  The address sits above the
/// process's segments, so the dispatch ends the process with
/// `sys: bad address`.
const USER_CODE_EXIT_BAD: &[u8] =
    &[0x20, 0x01, 0xa0, 0xd2, 0x21, 0x00, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4];

/// The user self-test's unknown syscall number: `mov x8, #999` then
/// `svc #0`, which names no call and ends the process with `sys: bad
/// syscall`.
const USER_CODE_BADSYS: &[u8] = &[0xe8, 0x7c, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4];

/// The user self-test's text write: `mov x0, #0x10000` then `str x0, [x0]`,
/// a store to the process's own text page, which is read-only to it.
const USER_CODE_WRITE: &[u8] = &[0x20, 0x00, 0xa0, 0xd2, 0x00, 0x00, 0x00, 0xf9];

/// The user self-test's reader: `sub x1, sp, #0x2000`, then in a loop
/// `mov x0, #0`, `mov x2, #0x2000`, `mov x3, #-1`, `mov x8, #8` and `svc #0`,
/// an 8 KiB `pread` of descriptor 0 at its own offset into the stack.
const USER_CODE_READ: &[u8] = &[
    0xe1, 0x0b, 0x40, 0xd1, 0x00, 0x00, 0x80, 0xd2, 0x02, 0x00, 0x84, 0xd2, 0x03, 0x00, 0x80, 0x92,
    0x08, 0x01, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0xfb, 0xff, 0xff, 0x17,
];

/// The user self-test's pipe reader: [`USER_CODE_READ`] with `mov x3, #0`, a
/// `pread` at offset 0.
const USER_CODE_READ_AT: &[u8] = &[
    0xe1, 0x0b, 0x40, 0xd1, 0x00, 0x00, 0x80, 0xd2, 0x02, 0x00, 0x84, 0xd2, 0x03, 0x00, 0x80, 0xd2,
    0x08, 0x01, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0xfb, 0xff, 0xff, 0x17,
];

/// The user self-test's failing exec: `sub x2, sp, #0x400`, then in a loop
/// `mov x0, #0x1ff2`, `movk x0, #1, lsl #16`, `mov x1, #14`, `mov x3, #64`, `mov x8, #17` and
/// `svc #0`, an `exec` of [`EXEC_PATH`], which the data segment ends with,
/// and 64 empty arguments from the zeroed stack.
const USER_CODE_EXEC: &[u8] = &[
    0xe2, 0x03, 0x10, 0xd1, 0x40, 0xfe, 0x83, 0xd2, 0x20, 0x00, 0xa0, 0xf2, 0xc1, 0x01, 0x80, 0xd2,
    0x03, 0x08, 0x80, 0xd2, 0x28, 0x02, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0xfa, 0xff, 0xff, 0x17,
];

/// The file the user self-test's failing exec names: text, not a program.
const EXEC_PATH: &[u8] = b"/boot/lib/motd";

/// The user self-test's sleeper: `mov x0, #30`, `mov x8, #4` and `svc #0`,
/// a 30 ms `sleep`, in a loop.
const USER_CODE_SLEEP: &[u8] = &[
    0xc0, 0x03, 0x80, 0xd2, 0x88, 0x00, 0x80, 0xd2, 0x01, 0x00, 0x00, 0xd4, 0xfd, 0xff, 0xff, 0x17,
];

/// Make one user process of the user self-test: an address space with a text
/// page at [`USER_TEXT_VA`] holding `code`, a data page at [`USER_DATA_VA`]
/// holding `data` at the page's end when it is given, and the user stack at
/// the top of the user address space, and the process itself entering at
/// the text with the stack pointer at the stack's top.  The mappings mask interrupts
/// themselves; the text fill stays masked here, as the scheduler keeps them
/// masked across a switch, so nothing runs under another space's table
/// halfway through.  The process holds the descriptors of `fdg`, if any.
fn user_selftest_proc(
    name: &str,
    code: &[u8],
    data: Option<&[u8]>,
    fdg: Option<alloc::sync::Arc<port::fd::FdGroup>>,
) -> port::proc::Pid {
    let Some(aspace) = port::arch::aspace_make() else {
        panic!("user: self-test failed: cannot make the address space for {name}");
    };
    let text = port::segment::Segment::new(
        port::segment::Kind::Text,
        USER_TEXT_VA,
        USER_TEXT_VA + port::mem::PAGE_SIZE_4K,
        port::segment::Perms::of(port::segment::Kind::Text),
    );
    let data_seg = data.map(|_| {
        port::segment::Segment::new(
            port::segment::Kind::Data,
            USER_DATA_VA,
            USER_DATA_VA + port::mem::PAGE_SIZE_4K,
            port::segment::Perms::of(port::segment::Kind::Data),
        )
    });
    let stack = port::segment::Segment::new(
        port::segment::Kind::Stack,
        port::segment::USTKTOP - port::segment::USTACK_SIZE,
        port::segment::USTKTOP,
        port::segment::Perms::of(port::segment::Kind::Stack),
    );

    let mut mapped = port::arch::aspace_map(aspace, text.base, text.size(), text.perms)
        && port::arch::aspace_map(aspace, stack.base, stack.size(), stack.perms);
    if let Some(seg) = data_seg {
        mapped &= port::arch::aspace_map(aspace, seg.base, seg.size(), seg.perms);
    }
    let status = port::arch::splhi();
    let mut filled = port::arch::aspace_fill_text(aspace, text.base, code);
    port::arch::splx(status);
    if let (Some(seg), Some(bytes)) = (data_seg, data) {
        filled &= port::arch::aspace_copy_in(aspace, seg.top - bytes.len(), bytes);
    }
    assert!(
        mapped && filled,
        "user: self-test failed: cannot map the pages or fill the text or the data of {name}"
    );

    let mut segments = port::segment::Segments::new();
    assert!(segments.push(text).is_ok(), "user: self-test failed: the text segment of {name}");
    if let Some(seg) = data_seg {
        assert!(segments.push(seg).is_ok(), "user: self-test failed: the data segment of {name}");
    }
    assert!(segments.push(stack).is_ok(), "user: self-test failed: the stack segment of {name}");
    port::proc::uproc(name, aspace, segments, text.base, stack.top, fdg)
}

/// The user self-test: a kernel process makes six user processes from
/// hand-assembled instructions: one spins forever in EL0 and is seen to be
/// preempted, as this test runs on while it spins, one calls `exits` with a
/// message in its data segment that ends at the segment's last byte and the
/// test checks the parent collects exactly that message, one calls `exits`
/// with a pointer outside its segments and dies with `sys: bad address`, one
/// uses an unknown syscall
/// number and dies with `sys: bad syscall`, one writes to its own text
/// segment, and one executes an FP instruction, which the trap of FP at EL0
/// ends.  The test waits for each of the latter five with
/// [`port::proc::wait`] and checks the reason it dies with, then kills the
/// spinner through [`port::proc::kill`], which marks it to die at its next
/// return to EL0, runs [`kill_in_call_selftest`], and checks the used bytes
/// of the page allocator and the kernel heap returned to where they began.
/// Then it prints `user: self-test ok`.
fn user_selftest() {
    let start_used = pagealloc::usage_bytes().0;
    let start_heap = allocator::used_bytes();

    let spinner = user_selftest_proc("uspinner", USER_CODE_SPIN, None, None);
    let exiter = user_selftest_proc("uexit", USER_CODE_EXIT_OK, Some(EXIT_MSG), None);
    let badexiter = user_selftest_proc("ubadexit", USER_CODE_EXIT_BAD, None, None);
    let badsyser = user_selftest_proc("ubadsys", USER_CODE_BADSYS, None, None);
    let faultor = user_selftest_proc("ufault", USER_CODE_WRITE, None, None);

    let (pid, exit_reason) = port::proc::wait(exiter).expect("the exits child died");
    assert_eq!(pid, exiter);
    assert_eq!(
        exit_reason.as_bytes(),
        EXIT_MSG,
        "user: self-test failed: the exits process died with {exit_reason}, not its message"
    );

    let (pid, badaddr_reason) = port::proc::wait(badexiter).expect("the bad-address child died");
    assert_eq!(pid, badexiter);
    assert!(
        badaddr_reason.as_str() == "sys: bad address",
        "user: self-test failed: the bad-address process died with {badaddr_reason}, not a bad address"
    );

    let (pid, badsys_reason) = port::proc::wait(badsyser).expect("the bad-syscall child died");
    assert_eq!(pid, badsyser);
    assert!(
        badsys_reason.as_str() == "sys: bad syscall",
        "user: self-test failed: the unknown-number process died with {badsys_reason}, not a bad syscall"
    );

    let (pid, fault_reason) = port::proc::wait(faultor).expect("the fault child died");
    assert_eq!(pid, faultor);
    assert!(
        fault_reason.as_str().starts_with("fault: data abort"),
        "user: self-test failed: the text-write process died with {fault_reason}, not a data abort"
    );

    kill_and_collect(spinner);
    kill_in_call_selftest();

    assert_eq!(
        pagealloc::usage_bytes().0,
        start_used,
        "user: self-test failed: used bytes did not return to {start_used:#x}"
    );
    assert_eq!(
        allocator::used_bytes(),
        start_heap,
        "user: self-test failed: heap bytes did not return to {start_heap:#x}"
    );
    println!("user: self-test ok");
}

/// The number of processes [`kill_in_call_selftest`] kills in each kind of
/// call: a kill lands wherever the tick cut into the call, so more than one
/// is needed to land inside a lock.
const KILL_ROUNDS: usize = 8;

/// The kill self-test: user processes are killed while they are switched out
/// in a system call, and each must end with `killed` and leave no lock held.
/// One is killed before it first runs, and one asleep in `sleep`.  Then
/// [`KILL_ROUNDS`] are killed in a loop of `pread`s of the one Chan they all
/// share, and as many in a loop of failing `exec`s, each after 10 ms, when
/// the tick has preempted it wherever it was.  Then
/// [`kill_in_pipe_selftest`] runs.  A lock left held stops the next round, or
/// init, whose own reads and execs follow.
fn kill_in_call_selftest() {
    kill_and_collect(user_selftest_proc("unrun", USER_CODE_SPIN, None, None));

    let sleeper = user_selftest_proc("usleeper", USER_CODE_SLEEP, None, None);
    port::sleep::sleep_ms_uninterrupted(10);
    kill_and_collect(sleeper);

    let ns = port::namespace::boot().expect("there is memory");
    let zero = || {
        let chan = port::namespace::lookup(&ns, b"/dev/zero", true).expect("the zero file walks");
        port::dev::open(chan, port::syscall::OREAD).expect("the zero file opens")
    };
    let fdg = alloc::sync::Arc::new(port::fd::FdGroup::with_std(zero(), zero(), zero()));
    for _ in 0..KILL_ROUNDS {
        let reader = user_selftest_proc("ureader", USER_CODE_READ, None, Some(fdg.clone()));
        port::sleep::sleep_ms_uninterrupted(10);
        kill_and_collect(reader);
    }
    for _ in 0..KILL_ROUNDS {
        let execer = user_selftest_proc("uexecer", USER_CODE_EXEC, Some(EXEC_PATH), None);
        port::sleep::sleep_ms_uninterrupted(10);
        kill_and_collect(execer);
    }
    kill_in_pipe_selftest();
}

/// Kill two processes blocked in `pread`s at an explicit offset, which take
/// no turns on the Chan, of one empty pipe that stays open: one sleeps for data and
/// the other for its turn.  The second is killed first, and ends while the first
/// sleeps on with the turn.  Both end with `killed`.
fn kill_in_pipe_selftest() {
    let (read_end, write_end) =
        port::devpipe::make().expect("user: self-test failed: the kill pipe was not made");
    let [first, second] = [(); 2].map(|_| {
        let end = || read_end.clone();
        let fdg = alloc::sync::Arc::new(port::fd::FdGroup::with_std(end(), end(), end()));
        let reader = user_selftest_proc("upipereader", USER_CODE_READ_AT, None, Some(fdg));
        while !port::proc::is_asleep(reader) {
            port::proc::yield_now();
        }
        reader
    });
    kill_and_collect(second);
    assert!(
        port::proc::is_asleep(first),
        "user: self-test failed: the reader with the turn did not sleep on"
    );
    kill_and_collect(first);
    drop(write_end);
}

/// Kill the user process `pid`, a child of the caller, wait for it, and
/// check it died with `killed`.
fn kill_and_collect(pid: port::proc::Pid) {
    port::proc::kill(pid).expect("the process to kill lives");
    collect_killed(pid);
}

/// Wait for the killed process `pid`, a child of the caller, and check it
/// died with `killed`.
fn collect_killed(pid: port::proc::Pid) {
    let (died, reason) = port::proc::wait(pid).expect("the killed child died");
    assert_eq!(died, pid);
    assert!(
        reason.as_str() == "killed",
        "user: self-test failed: process {pid} died with {reason}, not killed"
    );
}

mod runtime;
