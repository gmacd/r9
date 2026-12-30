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
mod cpus;
mod devcons;
mod deviceutil;
mod display;
mod ecam;
mod emmc;
mod ethernet;
mod fatal;
mod fp;
mod gic;
mod hdmi;
mod io;
mod kmem;
mod kstack;
mod mailbox;
mod mip;
mod neighbours;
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
mod stack;
mod swtch;
mod timer;
mod trap;
mod uartmini;
mod uartpl011;
mod usb;
#[cfg(not(test))]
mod usercopy;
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
    trap::init_cpu(0);
    devcons::register_early_console();
    println!("main9: started");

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

    kstack::make_tables();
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

    pagealloc::init_page_counts();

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
    fatal::join();
    trap::spllo();
    gic::selftest();

    if let Err(err) = timer::init(&dt) {
        panic!("error:Couldn't initialise the timer: {err}");
    }
    timer::selftest();
    screen::init(&dt);
    ethernet::stop(&dt, rp1.as_mut());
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
    cpus::start(&dt);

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

    assert!(!port::proc::is_any_scheduling(), "cpus: self-test failed: one runs processes already");
    port::proc::kproc("boot", boot_process, dtb_va);
    cpus::run_processes();

    port::proc::scheduler()
}

/// The first kernel process: run the self-tests, then load `init` from the
/// boot archive, which keeps a shell on the console, and wait for it to
/// exit.  [`boot_main`] creates it, with the address of the DTB, and becomes the scheduler.
fn boot_process(dtb_va: usize) {
    scheduler_selftest();
    sleep_selftest();
    qlock_selftest();
    preempt_selftest();
    addrspace_selftest();
    aspace::selftest();
    aspace::text_selftest();
    neighbours::selftest();
    user_selftest();
    call_selftest();
    memory_selftest();
    crowd_selftest();
    speed_selftest();
    heap_speed();
    lock_speed();
    check_none_left();
    usb::test();
    boot_init(dtb_va);
}

/// The file of the program `name` in the boot archive's `bin`.
fn find_program(name: &str) -> Option<&'static [u8]> {
    let image = bootfiles::BOOT;
    (0..port::bootfs::count(image).unwrap_or(0))
        .filter_map(|i| port::bootfs::entry(image, i))
        .find(|(path, _)| path.strip_prefix(b"bin/") == Some(name.as_bytes()))
        .map(|(_, data)| data)
}

/// Make a user process of the program `name` of the boot archive's `bin`, with the console as its
/// descriptors 0, 1 and 2 and the arguments `args`.
///
/// This is not inlined, because what it loads is large for the caller's stack frame.
#[inline(never)]
fn boot_program(name: &str, args: &[&[u8]]) -> port::proc::Pid {
    let Some(program) = find_program(name) else {
        panic!("{name}: the boot archive holds no bin/{name}");
    };
    let loaded = match port::proc::load_image(&program, None, args) {
        Ok(loaded) => loaded,
        Err(err) => panic!("{name}: cannot load: {err}"),
    };
    port::proc::uproc_loaded(name, loaded, Some(init_fds()))
}

/// Wait until each of `pids`, processes that the caller made, has ended, and free its place in
/// the process table.
fn collect(pids: impl IntoIterator<Item = port::proc::Pid>) {
    for pid in pids {
        port::proc::wait(pid).expect("the process ends");
    }
}

/// Check that the self-tests have left no process.  This must come before [`usb::test`], which
/// on a board with an RP1 makes a process that never ends, as a wait would then never end either.
fn check_none_left() {
    let left = port::proc::wait(0);
    assert!(left.is_err(), "a self-test left a process: {left:?}");
}

/// Wait until no process that has ended still gives back memory, before a look at how much is
/// used.
fn wait_until_all_ended() {
    while port::proc::is_any_ending() {
        port::proc::yield_now();
    }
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

/// The messages init exits with when a shell asked it to stop, and what the kernel does then,
/// once all is back.  After a halt it stays, for the reset keys.
const INIT_OK: [(&str, Option<devcons::Leave>); 3] = [
    ("init: halt", None),
    ("init: shutdown", Some(devcons::Leave::Off)),
    ("init: reboot", Some(devcons::Leave::Reset)),
];

/// Load the `bin/init` entry of the boot archive as a user process with the console as its
/// descriptors 0, 1 and 2, wait for it to exit, and print the message it exited with.  Its
/// arguments are `init` and, if the DTB at `dtb_va` has a boot argument `windows`, that one, as
/// `windows=no`.  The message is the reason the process table keeps for it.  When that is
/// one of [`INIT_OK`], the used bytes of the page allocator and of the kernel heap must have
/// returned to where they began: init ends every other process before it exits so, and one that leaks a page of
/// its fork, or a reference that keeps a Chan, a descriptor group or a name-space group on the
/// heap, fails the boot check.  Some may still give back theirs on other CPUs, which is waited
/// for.  A line then says that all is back.  An init that ended in any other way, killed
/// or by a failed check, may leave children and files behind, so then the one line
/// `init died: <reason>` is all there is.
fn boot_init(dtb_va: usize) {
    let start_used = pagealloc::usage_bytes().0;
    let start_heap = allocator::used_bytes();
    port::proc::set_broken_limit(port::proc::BROKEN_DEFAULT).expect("it is a limit");
    let pid = {
        // SAFETY: `main9` read the DTB there, and its pages are never given out.
        let dt = unsafe { DeviceTree::from_usize(dtb_va).unwrap() };
        match dt.boot_args("windows").next() {
            Some(value) => {
                boot_program("init", &[b"init", alloc::format!("windows={value}").as_bytes()])
            }
            None => boot_program("init", &[b"init"]),
        }
    };
    let reason = match port::proc::wait(pid) {
        Ok((_pid, reason)) => reason,
        Err(err) => panic!("init: cannot wait: {err}"),
    };
    let Some((_, leave)) = INIT_OK.iter().find(|(ok, _)| *ok == reason.as_str()) else {
        println!("init died: {}", reason.as_str());
        usb::let_all_go();
        usb::stop(usb::End::Idle);
        return;
    };
    println!("init: exited: {}", reason.as_str());
    wait_until_all_ended();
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
    if let Some(how) = leave {
        devcons::leave(*how);
    }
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
/// three times, yielding between, then exit; the caller waits until
/// both are dead and prints `sched: self-test ok` if the buffer holds
/// three `a`s and three `b`s, else panics.  Preemption lets the two
/// processes run in any interleave, so the letters need not alternate; each
/// append is atomic under the buffer's lock and each process appends its
/// letter three times, so three of each letter in any order is what
/// preemption guarantees.
fn scheduler_selftest() {
    let pid_a = port::proc::kproc("a", selftest_letter, b'a' as usize);
    let pid_b = port::proc::kproc("b", selftest_letter, b'b' as usize);
    collect([pid_a, pid_b]);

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

    collect([waker]);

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

    collect([holder, contender]);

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

/// The preempt self-test's flag: the process started after the spinners
/// raises it, and the spinners, which never yield, watch for it.
static PREEMPT_FLAG: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

/// The preempt self-test's count of the spinners that saw the flag.
static PREEMPT_SPUN: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// How long each of the preempt self-test's spinners waits for the flag, in
/// nanoseconds.  It takes some 20 ms, and longer in an emulator whose host has too much to do.
/// The watchdog must not end the wait first.
const PREEMPT_BUDGET: u64 = 10_000_000_000;

/// The preempt self-test: as many processes as there may be CPUs spin in a loop that never yields
/// while another, started after them, sets a flag; the spinners see the flag
/// within 10 s by [`timer::monotonic_ns`], else panic.  The waker is behind them all on
/// the run queue, so it runs only because the tick's reschedule mark preempts one, and the
/// test passes only with preemption working, and prints `preempt:
/// self-test ok`.
fn preempt_selftest() {
    let spinners =
        [(); port::mach::MAX_CPUS].map(|()| port::proc::kproc("spinner", selftest_spin, 0));
    let waker = port::proc::kproc("waker", selftest_flag, 0);

    collect(spinners.into_iter().chain([waker]));

    assert_eq!(
        PREEMPT_SPUN.load(core::sync::atomic::Ordering::Relaxed),
        spinners.len(),
        "preempt: self-test failed: a spinner never saw the flag"
    );
    println!("preempt: self-test ok");
}

/// One of the preempt self-test's spinners: spin without yielding until the flag
/// is raised, panicking if the budget runs out first, then record that it
/// saw the flag and return so the process exits.
fn selftest_spin(_arg: usize) {
    let start = timer::monotonic_ns();
    while !PREEMPT_FLAG.load(core::sync::atomic::Ordering::Relaxed) {
        if timer::monotonic_ns().wrapping_sub(start) > PREEMPT_BUDGET {
            panic!("preempt: self-test failed: spinner did not see the flag within 10 s");
        }
        core::hint::spin_loop();
    }
    PREEMPT_SPUN.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
}

/// The preempt self-test's waker: raise the flag the spinners watch, then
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
/// themselves.  The process holds the descriptors of `fdg`, if any.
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

    let load = port::elf::Load {
        vaddr: text.base,
        mem_size: text.size(),
        offset: 0,
        file_size: code.len(),
        flags: port::elf::PF_X,
    };
    let mut buf = [0u8; 64];
    let hold = port::proc::text::Hold::read(&code, None, &[load], &mut buf)
        .unwrap_or_else(|err| panic!("user: self-test failed: the text of {name}: {err}"));
    let mut mapped =
        hold.map(aspace) && port::arch::aspace_map(aspace, stack.base, stack.size(), stack.perms);
    if let Some(seg) = data_seg {
        mapped &= port::arch::aspace_map(aspace, seg.base, seg.size(), seg.perms);
    }
    let mut filled = true;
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
    let space = port::proc::Space::new(aspace, segments, Some(hold));
    let loaded = port::proc::Loaded {
        space: space.expect("user: self-test failed: no memory for a space"),
        file: None,
        entry: text.base,
        sp: stack.top,
        argc: 0,
        argv: 0,
        args: port::proc::Args::join(&[]),
    };
    port::proc::uproc_loaded(name, loaded, fdg)
}

/// The user self-test: a kernel process makes six user processes from hand-assembled
/// instructions: one spins forever in EL0 while the others run, one calls `exits` with a message
/// in its data segment that ends at the segment's last byte and the test checks the parent
/// collects exactly that message, one calls `exits` with a pointer outside its segments and dies
/// with `sys: bad address`, one uses an unknown syscall number and dies with `sys: bad syscall`,
/// one writes to its own text segment, and one executes an FP instruction, which the trap of FP
/// at EL0 ends.  The test waits for each of the latter five with [`port::proc::wait`] and checks
/// the reason it dies with, then kills the spinner through [`port::proc::kill`], which marks it
/// to die at its next return to EL0, runs [`kill_in_call_selftest`], and checks the used bytes of
/// the page allocator and the kernel heap returned to where they began.  Then it prints `user:
/// self-test ok`.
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

/// Kill a process, and check that it has ended and given all back after
/// [`wait_until_all_ended`], which begins while it still does so, unless that is over already.
fn wait_selftest() {
    wait_until_all_ended();
    let pid = user_selftest_proc("ending", USER_CODE_SPIN, None, None);
    port::proc::kill(pid).expect("the process to kill lives");
    while !port::proc::is_any_ending() && !port::proc::is_dead(pid) {
        core::hint::spin_loop();
    }
    wait_until_all_ended();
    assert!(port::proc::is_dead(pid), "user: self-test failed: the wait ended too early");
    collect_killed(pid);
}

/// The kill self-test: user processes are killed while they are switched out in a system call,
/// and each must end with `killed` and leave no lock held.  One is killed as soon as it is made,
/// maybe before it first runs, by [`wait_selftest`], and one asleep in `sleep`.  Then
/// [`KILL_ROUNDS`] are killed in a loop of `pread`s of the one Chan they all share, and as many
/// in a loop of failing `exec`s, each after 10 ms, wherever it is then, on another CPU or
/// preempted.  Then [`kill_in_pipe_selftest`] runs.  A lock left held stops the next round, or
/// init, whose own reads and execs follow.
fn kill_in_call_selftest() {
    wait_selftest();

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

/// How many of the last 64 wakes [`call_selftest`] wants to be quick, how many it tries at most,
/// and the part of a tick that is quick.
const CALL_QUICK: u32 = 32;
const CALL_TRIES: usize = 2000;
const CALL_PART: u64 = 16;

/// The process of the call self-test that is woken: where it sleeps, and the wakes it was given
/// and has seen.
static CALL_RENDEZ: port::sleep::Rendez = port::sleep::Rendez::new();
static CALLS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
static ANSWERS: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

/// The call self-test: a process that is woken while the one that wakes it computes on runs on
/// another CPU at once, since that is interrupted.  Without the interrupt some CPU would still
/// find it at its next tick, so half of the last wakes are to take a small part of a tick; any of
/// them may be slow under an emulator.  Before each, the CPU that the process slept on is given
/// the time to idle.  On one CPU there is nothing to check.
fn call_selftest() {
    use core::sync::atomic::Ordering::{Acquire, Release};
    if cpus::count() == 1 {
        return;
    }
    let called = port::proc::kproc("called", selftest_answer, 0);
    let quick_ns = timer::tick_period_ns() / CALL_PART;
    let (mut quick, mut tries) = (0u64, 0);
    while quick.count_ones() < CALL_QUICK {
        assert!(tries < CALL_TRIES, "call: self-test failed: too few of {tries} wakes were quick");
        tries += 1;
        timer::wait_for(quick_ns, &mut || false);
        while !CALL_RENDEZ.is_sleeping() {
            core::hint::spin_loop();
        }
        let start = timer::monotonic_ns();
        CALLS.store(tries, Release);
        CALL_RENDEZ.wakeup();
        while ANSWERS.load(Acquire) != tries {
            core::hint::spin_loop();
        }
        quick = quick << 1 | u64::from(timer::monotonic_ns() - start < quick_ns);
    }
    CALLS.store(usize::MAX, Release);
    CALL_RENDEZ.wakeup();
    collect([called]);
    println!("call: self-test ok, after {tries} wakes");
}

/// The process of the call self-test that is woken: answer each call until the last.
fn selftest_answer(_arg: usize) {
    use core::sync::atomic::Ordering::{Acquire, Release};
    let mut seen = 0;
    while seen != usize::MAX {
        CALL_RENDEZ.sleep_uninterrupted(|| CALLS.load(Acquire) != seen);
        seen = CALLS.load(Acquire);
        ANSWERS.store(seen, Release);
    }
}

/// The processes of [`memory_selftest`], more than there are CPUs, the rounds of each, and the
/// sizes of the blocks it has in each round.  The last two are too large for the heap's lists of
/// sizes, and the smaller is freed last, so that the larger is then found behind it.
const MEMORY_PROCS: usize = 2 * port::mach::MAX_CPUS;
const MEMORY_ROUNDS: usize = 100;
const MEMORY_SIZES: [usize; 4] = [40, 900, 20_000, 17_000];

/// The memory self-test: several processes take blocks of the kernel heap and pages at once,
/// and each finds in its own what it wrote.  At the end all memory is back.
fn memory_selftest() {
    let used = || (pagealloc::usage_bytes().0, allocator::used_bytes());
    wait_until_all_ended();
    let start = used();
    let pids: [_; MEMORY_PROCS] =
        core::array::from_fn(|n| port::proc::kproc("memory", selftest_memory, n + 1));
    collect(pids);
    wait_until_all_ended();
    assert_eq!(used(), start, "memory: self-test failed: memory was lost");
    println!("memory: self-test ok");
}

/// A process of the memory self-test, which fills what it takes with the byte `own`.
fn selftest_memory(own: usize) {
    const LEN: usize = port::mem::PAGE_SIZE_4K;
    let own = own as u8;
    for _ in 0..MEMORY_ROUNDS {
        let blocks = MEMORY_SIZES.map(|size| alloc::vec![own; size]);
        let page = pagealloc::allocate_physpage().expect("there is memory");
        // SAFETY: the page is this process's, and mapped for the length of the call.
        vm::with_tmp_page(page, |page| unsafe { page.write_bytes(own, LEN) });
        assert!(pagealloc::share_physpage(page), "memory: self-test failed: a page is not shared");
        port::proc::yield_now();

        let is_own = blocks.iter().flatten().all(|&byte| byte == own);
        assert!(is_own, "memory: self-test failed: another wrote a block");
        // SAFETY: as above, and nobody writes the page.
        let is_own = vm::with_tmp_page(page, |page| unsafe {
            core::slice::from_raw_parts(page, LEN).iter().all(|&byte| byte == own)
        });
        assert!(is_own, "memory: self-test failed: another wrote a page");
        for is_shared in [true, false] {
            let found = pagealloc::is_physpage_shared(page);
            assert!(found == is_shared, "memory: self-test failed: a wrong count");
            pagealloc::free_physpage(page).expect("the page is allocated");
        }
    }
}

/// How often [`crowd_selftest`] runs its program at most, on a machine that is so slow
/// that a CPU gets to do nothing meanwhile.
const CROWD_TRIES: usize = 5;

/// The crowd self-test: a program has more processes than there are CPUs compute, sleep, fork,
/// exec, write memory they share and end, all at once.  Then they use one descriptor group, one
/// name space, a mounted server and a pipe together, 10000 that share the memory of the program
/// start and end, and last some read all that `/proc` has of
/// others that fork, exec and end.  It ends well only if each did it right.
/// Every CPU must have run some of them, and all memory be given back.  Then it prints how many
/// CPUs did.
fn crowd_selftest() {
    if find_program("selftest").is_none() {
        println!("crowd: not tested: the boot archive has no selftest");
        return;
    }
    let start_used = pagealloc::usage_bytes().0;
    let start_heap = allocator::used_bytes();
    let before = port::mach::user_picks();
    let ran = || {
        let picks = port::mach::user_picks();
        picks.iter().zip(before).filter(|&(&now, before)| now > before).count()
    };
    for _ in 0..CROWD_TRIES {
        let pid = boot_program("selftest", &[b"selftest", b"crowd"]);
        let (_, reason) = port::proc::wait(pid).expect("the crowd ends");
        assert!(reason.as_str().is_empty(), "crowd: self-test failed: {}", reason.as_str());
        if ran() == cpus::count() {
            break;
        }
    }
    assert_eq!(ran(), cpus::count(), "crowd: self-test failed: a cpu ran no process");
    wait_until_all_ended();
    let used = (pagealloc::usage_bytes().0, allocator::used_bytes());
    assert_eq!(used, (start_used, start_heap), "crowd: self-test failed: memory was lost");
    println!("crowd: self-test ok, {} cpus ran processes", ran());
}

/// The processes of [`speed_selftest`], and the turns of a loop that each takes in a round.
const SPEED_PROCS: usize = 4;
const SPEED_TURNS: u64 = 10_000_000;

/// How many processes of the speed self-test still compute, and who waits for them.
static SPEED_LEFT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
static SPEED_RENDEZ: port::sleep::Rendez = port::sleep::Rendez::new();

/// The speed self-test: print how long four processes that only compute take at once, and how
/// long one takes for the work of all four, as they would on one CPU.  It checks neither, since
/// both depend on what else the host of an emulator does.
fn speed_selftest() {
    let at_once = compute(SPEED_PROCS, 1);
    let alone = compute(1, SPEED_PROCS);
    println!(
        "speed: 4 processes compute for {} ms on {} cpus, {} ms on one",
        at_once / 1_000_000,
        cpus::count(),
        alone / 1_000_000
    );
}

/// The free blocks that [`heap_speed`] makes are in this many chains, so that two that lie together
/// aren't freed one after the other, and this many bytes of the heap stay as they are.
const HEAP_CHAINS: usize = 61;
const HEAP_LEFT: usize = 128 * 1024;

/// Print how long the heap takes, with interrupts off, to join what was freed when that is most: it
/// was used up in its smallest blocks, and a larger one is wanted.  This checks nothing.
#[inline(never)]
fn heap_speed() {
    use ::alloc::alloc::{Layout, alloc, dealloc};
    let small = Layout::new::<[u64; 8]>();
    let large = Layout::new::<[u64; 2 * HEAP_LEFT / 8]>();
    let free = allocator::SIZE - allocator::used_bytes();
    let mut chains = [core::ptr::null_mut::<*mut u8>(); HEAP_CHAINS];
    let mut count = 0;
    while count < free.saturating_sub(HEAP_LEFT) / small.size() {
        // SAFETY: the block has room for a pointer, which is how it is kept in its chain.
        unsafe {
            let block = alloc(small).cast::<*mut u8>();
            if block.is_null() {
                break;
            }
            block.write(chains[count % HEAP_CHAINS].cast());
            chains[count % HEAP_CHAINS] = block;
        }
        count += 1;
    }
    for mut block in chains {
        while !block.is_null() {
            // SAFETY: each block of a chain is from `alloc`, and is freed once.
            unsafe {
                let next = block.read();
                dealloc(block.cast(), small);
                block = next.cast();
            }
        }
    }
    let start = timer::monotonic_ns();
    // SAFETY: the size isn't 0.
    let block = core::hint::black_box(unsafe { alloc(large) });
    let took = timer::monotonic_ns() - start;
    if !block.is_null() {
        // SAFETY: it is from `alloc` with this layout.
        unsafe { dealloc(block, large) };
    }
    println!("heap: {count} free blocks are joined in {} us", took / 1000);
}

/// How often each process of [`lock_speed`] takes the lock, and the turns of a loop for which it has
/// it.
const LOCK_ROUNDS: usize = 20_000;
const LOCK_TURNS: usize = 20;

/// The lock that they take, how many are ready to, and what they waited: how often it was less than
/// each power of two in nanoseconds, but not less than the one before, and the longest.
static LOCK: port::mcslock::IrqLock<usize> = port::mcslock::IrqLock::new("speed", 0);
static LOCK_READY: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);
static LOCK_WAITS: [core::sync::atomic::AtomicUsize; 40] =
    [const { core::sync::atomic::AtomicUsize::new(0) }; 40];
static LOCK_LONGEST: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Print how long CPUs wait for a lock that all of them want all the time.  This checks nothing.
fn lock_speed() {
    use core::sync::atomic::{AtomicUsize, Ordering::Acquire, Ordering::Relaxed};
    let cpus = cpus::count();
    SPEED_LEFT.store(cpus, Relaxed);
    let start = timer::monotonic_ns();
    let pids: [_; port::mach::MAX_CPUS] =
        core::array::from_fn(|at| (at < cpus).then(|| port::proc::kproc("lock", contend, cpus)));
    SPEED_RENDEZ.sleep_uninterrupted(|| SPEED_LEFT.load(Acquire) == 0);
    let took = timer::monotonic_ns() - start;
    collect(pids.into_iter().flatten());
    let all = LOCK.with(|count| *count);
    let under = |part: usize| {
        let mut left = all - all / part;
        let is_last = |waits: &AtomicUsize| {
            left = left.saturating_sub(waits.load(Relaxed));
            left == 0
        };
        1u64 << LOCK_WAITS.iter().position(is_last).unwrap_or(LOCK_WAITS.len())
    };
    println!(
        "lock: {cpus} cpus take it {all} times in {} us; waits: half under {} ns, 99% {}, 99.9% {}, longest {}",
        took / 1000,
        under(2),
        under(100),
        under(1000),
        LOCK_LONGEST.load(Relaxed)
    );
}

/// A process of [`lock_speed`], which waits until as many as there are CPUs are ready.  With
/// interrupts off, a wait is not longer for what else its CPU does.
fn contend(cpus: usize) {
    use core::sync::atomic::Ordering::{AcqRel, Relaxed};
    LOCK_READY.fetch_add(1, Relaxed);
    while LOCK_READY.load(Relaxed) < cpus {
        core::hint::spin_loop();
    }
    for _ in 0..LOCK_ROUNDS {
        let status = port::arch::splhi();
        let start = timer::counter_in_order();
        let end = LOCK.with(|count| {
            let end = timer::counter_in_order();
            *count += 1;
            (0..LOCK_TURNS).for_each(|turn| _ = core::hint::black_box(turn));
            end
        });
        port::arch::splx(status);
        let waited = port::arch::counter_to_ns(end.saturating_sub(start));
        let power = (u64::BITS - waited.leading_zeros()) as usize;
        LOCK_WAITS[power.min(LOCK_WAITS.len() - 1)].fetch_add(1, Relaxed);
        LOCK_LONGEST.fetch_max(waited, Relaxed);
    }
    if SPEED_LEFT.fetch_sub(1, AcqRel) == 1 {
        SPEED_RENDEZ.wakeup();
    }
}

/// How many nanoseconds `procs` processes take, [`SPEED_PROCS`] at most, that each compute for
/// `rounds` rounds.  They have ended when this returns, so that the next look at how much memory
/// is used does not find their stacks.
fn compute(procs: usize, rounds: usize) -> u64 {
    use core::sync::atomic::Ordering::{Acquire, Relaxed};
    SPEED_LEFT.store(procs, Relaxed);
    let start = timer::monotonic_ns();
    let pids: [_; SPEED_PROCS] = core::array::from_fn(|at| {
        (at < procs).then(|| port::proc::kproc("computer", selftest_compute, rounds))
    });
    SPEED_RENDEZ.sleep_uninterrupted(|| SPEED_LEFT.load(Acquire) == 0);
    let took = timer::monotonic_ns() - start;
    collect(pids.into_iter().flatten());
    took
}

/// A process of the speed self-test, which wakes the one that waits if it is the last.
fn selftest_compute(rounds: usize) {
    for turn in 0..rounds as u64 * SPEED_TURNS {
        core::hint::black_box(turn);
    }
    if SPEED_LEFT.fetch_sub(1, core::sync::atomic::Ordering::AcqRel) == 1 {
        SPEED_RENDEZ.wakeup();
    }
}
