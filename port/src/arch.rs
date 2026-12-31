//! The machine interface: the functions portable code needs from the
//! machine, starting with interrupt masking, the scheduler's context
//! switches, and the user address spaces.
//!
//! Each kernel crate defines the `arch_*` functions with
//! `#[unsafe(no_mangle)]`, and this module's wrappers are what kernel code
//! uses.  In a test build the functions act on thread-local state or fakes,
//! since the real instructions cannot run there.
//!
//! The interface is `unsafe extern "Rust"` functions rather than a trait
//! because the portable code calls these directly, with no machine object
//! to hold a trait object: each kernel binary links exactly one machine's
//! definitions, and this crate's test build swaps the fakes in under
//! `cfg(test)`.  A trait would ask every caller to carry a `&dyn` of it to
//! nowhere in particular.
//!
//! `arch_cpu_id` returns the number of the CPU running the kernel; the
//! per-CPU state in [`crate::mach`] is found through it.

/// A saved machine context: the registers a context switch stores from the
/// running process and loads into the next one.  The layout belongs to the
/// machine, which treats it as its own label type; the size covers every
/// architecture's saved state.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct ArchContext([u64; 16]);

impl ArchContext {
    /// A context holding no saved state, for a scheduler that has not
    /// switched away yet.
    pub const fn empty() -> ArchContext {
        ArchContext([0; 16])
    }
}

/// The value [`arch_kstack_alloc`] returns when the machine has no kernel
/// stack left.
pub const NO_STACK: usize = usize::MAX;

/// An allocated kernel stack: a slot in the machine's fixed region of kernel
/// stacks.  The machine owns the slot and the pages mapped for it; the handle
/// carries only the slot's number, so the process table holds a plain value,
/// with no raw pointer and no heap box.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct KStackHandle(usize);

/// The value [`arch_aspace_make`] returns when the machine cannot make an
/// address space.
pub const NO_AS: usize = usize::MAX;

/// The value [`arch_fork_state`] returns when the machine cannot make a
/// child's saved user state.
pub const NO_FORK_STATE: usize = 0;

/// An allocated user address space: the machine's root page table for one
/// process's user addresses, plus the pages mapped in it.  The machine owns
/// the pages and tables; the handle carries only the machine's number for the
/// space, so the process table holds a plain value, with no raw pointer and
/// no heap box.  A kernel process has none: kernel addresses translate
/// through the one shared kernel table on every machine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(transparent)]
pub struct AddrSpace(usize);

/// The registers of a program that runs in user mode, as the machine's trap frame has
/// them.  The layout belongs to the machine; the size covers every architecture's.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub struct UserContext([u64; 38]);

impl UserContext {
    /// A context that holds nothing.
    pub const fn empty() -> UserContext {
        UserContext([0; 38])
    }
}

/// The registers of a program from which its stack is walked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Links {
    /// The program counter.
    pub pc: usize,
    /// The link register: where the last call returns to.
    pub lr: usize,
    /// The frame pointer: the address of the newest frame record, which is that of the one
    /// before it and then a return address.
    pub fp: usize,
}

/// The floating-point and vector registers of a program.  The kernel is built not to
/// use them, so while a program runs in the kernel they still hold what is its own.
/// The layout belongs to the machine.
#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(C, align(16))]
pub struct FpState([u64; FP_WORDS]);

/// The words of an [`FpState`]: 32 vector registers of 16 bytes, the control register
/// and the status register.
pub const FP_WORDS: usize = 66;

/// Which words a debugger finds the status and the control register in.
const STATUS: usize = FP_WORDS - 2;
const CONTROL: usize = FP_WORDS - 1;

impl FpState {
    /// What a program starts with: every register zero, which rounds to the nearest
    /// and traps nothing.
    pub const fn new() -> FpState {
        FpState([0; FP_WORDS])
    }

    /// The word `i` of the vector registers, each with its lower word first, then the status
    /// register and then the control register.
    pub fn word(&self, i: usize) -> u64 {
        self.0[FpState::place(i)]
    }

    /// The state with such [`word`](FpState::word)s.
    #[inline(never)]
    pub fn from_words(words: &[u64; FP_WORDS]) -> FpState {
        FpState(core::array::from_fn(|i| words[FpState::place(i)]))
    }

    /// Where the word `i` is, since the machine keeps the control register before the status.
    const fn place(i: usize) -> usize {
        match i {
            STATUS => STATUS + 1,
            CONTROL => STATUS,
            _ => i,
        }
    }
}

impl Default for FpState {
    fn default() -> FpState {
        FpState::new()
    }
}

/// What a program starts with, to load from.
static NEW_FP_STATE: FpState = FpState::new();

/// How far a call of [`aspace_fork_pages`] came.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Forked {
    /// The pages below this address are in both spaces, and there may be more.
    To(usize),
    /// Every page is in both.
    All,
    /// There is no page left for a table of the new space, or a page is in as many spaces
    /// as can be counted.
    Failed,
}

/// What became of a copy from or to user memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Copied {
    /// How many bytes were copied, from the first on.
    pub done: usize,
    /// The user address of the fault that ended the copy, if it did not copy all.
    pub fault: usize,
}

/// Whether a page can be written after a call of [`own_page`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Owned {
    /// It can, and no other space sees what is written, but for shared memory.
    Yes,
    /// The space maps no page there, or one that is never written.
    NotWritable,
    /// It is to be copied first, and there is no page left for that.
    NoMemory,
}

/// The state of interrupts when they were read.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum IntrStatus {
    Disabled,
    Enabled,
}

#[cfg(not(test))]
unsafe extern "Rust" {
    fn arch_splhi() -> bool;
    fn arch_splx(enabled: bool);
    fn arch_islo() -> bool;
    fn arch_cpu_id() -> usize;
    fn arch_context_new(ctx: *mut ArchContext, stack: usize, entry: extern "C" fn() -> !);
    fn arch_switch(save: *mut ArchContext, next: *const ArchContext);
    fn arch_kstack_alloc() -> usize;
    fn arch_kstack_release(stack: usize);
    fn arch_idle();
    fn arch_interrupt_cpu(cpu: usize);
    fn arch_monotonic_ns() -> u64;
    fn arch_counter() -> u64;
    fn arch_counter_to_ns(steps: u64) -> u64;
    fn arch_aspace_make() -> usize;
    fn arch_aspace_map(
        aspace: usize,
        base: usize,
        len: usize,
        perms: crate::segment::Perms,
    ) -> bool;
    fn arch_aspace_unmap(aspace: usize, base: usize, len: usize) -> bool;
    fn arch_page_alloc() -> u64;
    fn arch_page_free(page: u64);
    fn arch_page_write(page: u64, offset: usize, src: *const u8, len: usize);
    fn arch_pages_to_text(pages: *const u64, count: usize);
    fn arch_aspace_share(
        aspace: usize,
        base: usize,
        pages: *const u64,
        count: usize,
        perms: crate::segment::Perms,
        is_uncached: bool,
    ) -> bool;
    fn arch_aspace_copy_in(aspace: usize, addr: usize, src: *const u8, len: usize) -> bool;
    fn arch_aspace_copy_out(aspace: usize, addr: usize, dst: *mut u8, len: usize) -> bool;
    fn arch_aspace_write(aspace: usize, addr: usize, src: *const u8, len: usize) -> Owned;
    fn arch_aspace_fork_pages(from: usize, to: usize, at: usize) -> Forked;
    fn arch_own_page(addr: usize) -> Owned;
    fn arch_is_user_page(addr: usize) -> bool;
    fn arch_user_copy_in(addr: usize, dst: *mut u8, len: usize) -> Copied;
    fn arch_user_copy_out(addr: usize, src: *const u8, len: usize) -> Copied;
    fn arch_aspace_free(aspace: usize);
    fn arch_aspace_switch(aspace: usize);
    fn arch_aspace_kernel();
    fn arch_enter_user_args(entry: usize, sp: usize, argc: usize, argv: usize, thread: usize);
    fn arch_user_start(frame: usize, entry: usize, sp: usize, argc: usize, argv: usize);
    fn arch_fork_state(frame: usize) -> usize;
    fn arch_fork_state_free(handle: usize);
    fn arch_enter_user_state(handle: usize);
    fn arch_user_sp(frame: usize) -> usize;
    fn arch_user_registers(stack: usize, registers: *mut UserRegisters);
    fn arch_set_user_registers(stack: usize, registers: *const UserRegisters);
    fn arch_set_user_step(stack: usize);
    fn arch_step_user();
    fn arch_user_links(context: *const UserContext) -> Links;
    fn arch_note_enter(frame: usize, kept: *mut UserContext, handler: usize, sp: usize, len: usize);
    fn arch_note_leave(frame: usize, kept: *const UserContext) -> u64;
    fn arch_fp_save(state: *mut FpState);
    fn arch_fp_load(state: *const FpState);
}

#[cfg(test)]
use core::cell::Cell;

#[cfg(test)]
std::thread_local! {
    static TEST_MASKED: Cell<bool> = const { Cell::new(false) };
    static TEST_CPU_ID: Cell<usize> = const { Cell::new(0) };
    static TEST_LOADED_ASPACE: Cell<Option<AddrSpace>> = const { Cell::new(None) };
    static TEST_PREEMPT: Cell<Option<TestPreempt>> = const { Cell::new(None) };
    static TEST_ENTRY: Cell<Option<std::boxed::Box<dyn FnOnce()>>> = const { Cell::new(None) };
    static TEST_PREEMPTED: Cell<bool> = const { Cell::new(false) };
    static TEST_FP: Cell<FpState> = const { Cell::new(FpState::new()) };
    static TEST_AT_RELEASE: Cell<Option<std::boxed::Box<dyn FnMut()>>> = const { Cell::new(None) };
}

/// What another process does when it cuts into the code under test, and how
/// many times interrupts come back on before it does.
#[cfg(test)]
struct TestPreempt {
    after: usize,
    other: std::boxed::Box<dyn FnOnce()>,
}

/// Run `op`, and in the middle of it run `other`, as another process that
/// the tick let in would: the tick can come wherever interrupts come back
/// on or the number of the CPU has been read with them on, and `other` runs when that has
/// been so `after` times before.  It
/// runs at the latest when `op` switches to the scheduler or returns.
/// Returns what `op` returned and whether `other` ran where interrupts came
/// back on.
#[cfg(test)]
pub fn preempt_after<R>(
    after: usize,
    other: impl FnOnce() + 'static,
    op: impl FnOnce() -> R,
) -> (R, bool) {
    TEST_PREEMPT.set(Some(TestPreempt { after, other: std::boxed::Box::new(other) }));
    TEST_PREEMPTED.set(false);
    let result = op();
    if let Some(preempt) = TEST_PREEMPT.take() {
        test_other(preempt.other);
    }
    (result, TEST_PREEMPTED.get())
}

/// Run `other` as [`preempt_after`] does when the code under test next switches to
/// the scheduler, for the `other` of a [`preempt_after`] that is not the last.
#[cfg(test)]
pub fn at_next_switch(other: impl FnOnce() + 'static) {
    preempt_next(usize::MAX, other);
}

/// Run `other` when interrupts have come back on `after` times more, or at the next
/// switch when that is first, for the `other` of a [`preempt_after`] that is not the
/// last.
#[cfg(test)]
pub fn preempt_next(after: usize, other: impl FnOnce() + 'static) {
    TEST_PREEMPT.set(Some(TestPreempt { after, other: std::boxed::Box::new(other) }));
}

#[cfg(test)]
unsafe fn arch_splhi() -> bool {
    TEST_MASKED.with(|masked| !masked.replace(true))
}

#[cfg(test)]
unsafe fn arch_splx(enabled: bool) {
    TEST_MASKED.with(|masked| masked.set(!enabled));
    if enabled {
        test_tick();
    }
}

/// Run `other`, what others do while the process under test waits.  The scheduler lets go of
/// its address space first, and loads it again after.
#[cfg(test)]
fn test_other(other: std::boxed::Box<dyn FnOnce()>) {
    let loaded = TEST_LOADED_ASPACE.take();
    other();
    TEST_LOADED_ASPACE.set(loaded);
}

/// Count a place where the tick can come, and run what [`preempt_after`] has for it.
#[cfg(test)]
fn test_tick() {
    match TEST_PREEMPT.take() {
        Some(preempt) if preempt.after > 0 => {
            TEST_PREEMPT.set(Some(TestPreempt { after: preempt.after - 1, ..preempt }));
        }
        Some(preempt) => {
            test_other(preempt.other);
            TEST_PREEMPTED.set(true);
        }
        None => {}
    }
}

#[cfg(test)]
unsafe fn arch_islo() -> bool {
    TEST_MASKED.with(|masked| !masked.get())
}

/// Run `f` as another CPU, `id`, does while this one is where it is: with its own number,
/// interrupts enabled and no address space loaded.
#[cfg(test)]
pub fn on_test_cpu<R>(id: usize, f: impl FnOnce() -> R) -> R {
    let here = (cpu_id(), TEST_MASKED.replace(false), TEST_LOADED_ASPACE.take(), TEST_FP.get());
    let tick = TEST_PREEMPT.take();
    set_test_cpu_id(id);
    let result = f();
    TEST_PREEMPT.set(tick);
    TEST_CPU_ID.set(here.0);
    TEST_MASKED.set(here.1);
    TEST_LOADED_ASPACE.set(here.2);
    TEST_FP.set(here.3);
    result
}

/// Run `op`, and `f` each time this thread is about to unload an address space, or to free one
/// or a kernel stack or a saved user state.
#[cfg(test)]
pub fn at_each_release<R>(f: impl FnMut() + 'static, op: impl FnOnce() -> R) -> R {
    TEST_AT_RELEASE.set(Some(std::boxed::Box::new(f)));
    let result = op();
    TEST_AT_RELEASE.set(None);
    result
}

#[cfg(test)]
fn test_release() {
    if let Some(mut f) = TEST_AT_RELEASE.take() {
        f();
        TEST_AT_RELEASE.set(Some(f));
    }
}

/// Set the CPU number this thread's test build reports, for tests of code
/// that reads [`cpu_id`].
#[cfg(test)]
pub fn set_test_cpu_id(id: usize) {
    TEST_CPU_ID.with(|cpu| cpu.set(id));
}

#[cfg(test)]
unsafe fn arch_cpu_id() -> usize {
    let id = TEST_CPU_ID.with(|cpu| cpu.get());
    if islo() {
        test_tick();
    }
    id
}

#[cfg(test)]
static TEST_MONOTONIC_NS: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Set the nanoseconds this test build's [`monotonic_ns`] reports, for
/// tests of code that reads the clock.
#[cfg(test)]
pub fn set_test_monotonic_ns(ns: u64) {
    TEST_MONOTONIC_NS.store(ns, core::sync::atomic::Ordering::Relaxed);
}

#[cfg(test)]
unsafe fn arch_monotonic_ns() -> u64 {
    TEST_MONOTONIC_NS.load(core::sync::atomic::Ordering::Relaxed)
}

/// A step of the counter is a nanosecond in this test build.
#[cfg(test)]
unsafe fn arch_counter() -> u64 {
    TEST_MONOTONIC_NS.load(core::sync::atomic::Ordering::Relaxed)
}

#[cfg(test)]
unsafe fn arch_counter_to_ns(steps: u64) -> u64 {
    steps
}

#[cfg(test)]
unsafe fn arch_context_new(_ctx: *mut ArchContext, _stack: usize, _entry: extern "C" fn() -> !) {}

/// The switch masks interrupts for the process that leaves, and the one that
/// runs meanwhile has them enabled.
#[cfg(test)]
unsafe fn arch_switch(_save: *mut ArchContext, _next: *const ArchContext) {
    if let Some(preempt) = TEST_PREEMPT.take() {
        let masked = TEST_MASKED.replace(false);
        test_other(preempt.other);
        TEST_MASKED.set(masked);
    }
}

#[cfg(test)]
static TEST_KSTACK_COUNT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

#[cfg(test)]
unsafe fn arch_kstack_alloc() -> usize {
    let count = TEST_KSTACK_COUNT.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    count + 1
}

#[cfg(test)]
unsafe fn arch_kstack_release(_stack: usize) {
    test_release();
}

#[cfg(test)]
unsafe fn arch_idle() {}

/// How many interrupts of [`interrupt_cpu`] each CPU has not taken.
#[cfg(test)]
static TEST_INTERRUPTS: [core::sync::atomic::AtomicUsize; crate::mach::MAX_CPUS] =
    [const { core::sync::atomic::AtomicUsize::new(0) }; crate::mach::MAX_CPUS];

#[cfg(test)]
unsafe fn arch_interrupt_cpu(cpu: usize) {
    TEST_INTERRUPTS[cpu].fetch_add(1, core::sync::atomic::Ordering::Release);
}

/// Have the CPU `cpu` take the interrupts of [`interrupt_cpu`], and say how many there were.
#[cfg(test)]
pub fn take_test_interrupts(cpu: usize) -> usize {
    TEST_INTERRUPTS[cpu].swap(0, core::sync::atomic::Ordering::Acquire)
}

/// Have no CPU interrupted.
#[cfg(test)]
pub(crate) fn forget_test_interrupts() {
    (0..crate::mach::MAX_CPUS).for_each(|cpu| _ = take_test_interrupts(cpu));
}

#[cfg(test)]
static TEST_AS_NEXT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(1);

#[cfg(test)]
unsafe fn arch_aspace_make() -> usize {
    let aspace = TEST_AS_NEXT.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    if crate::testspace::make(aspace) { aspace } else { NO_AS }
}

#[cfg(test)]
unsafe fn arch_aspace_map(
    aspace: usize,
    base: usize,
    len: usize,
    perms: crate::segment::Perms,
) -> bool {
    let status = splhi();
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(Some(AddrSpace(aspace))));
    let mapped = crate::testspace::map(aspace, base, len, perms);
    splx(status);
    mapped
}

#[cfg(test)]
unsafe fn arch_aspace_unmap(aspace: usize, base: usize, len: usize) -> bool {
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(Some(AddrSpace(aspace))));
    crate::testspace::unmap(aspace, base, len)
}

#[cfg(test)]
unsafe fn arch_page_alloc() -> u64 {
    crate::testspace::page_alloc().unwrap_or(NO_PAGE)
}

#[cfg(test)]
unsafe fn arch_page_free(page: u64) {
    crate::testspace::page_free(page);
}

#[cfg(test)]
unsafe fn arch_page_write(page: u64, offset: usize, src: *const u8, len: usize) {
    // SAFETY: the caller's slice names these bytes for the length of the call.
    let src = unsafe { core::slice::from_raw_parts(src, len) };
    crate::testspace::page_write(page, offset, src);
}

#[cfg(test)]
unsafe fn arch_pages_to_text(pages: *const u64, count: usize) {
    // SAFETY: the caller's slice names these pages for the length of the call.
    crate::testspace::pages_to_text(unsafe { core::slice::from_raw_parts(pages, count) });
}

#[cfg(test)]
unsafe fn arch_aspace_share(
    aspace: usize,
    base: usize,
    pages: *const u64,
    count: usize,
    perms: crate::segment::Perms,
    is_uncached: bool,
) -> bool {
    // SAFETY: the caller's slice names these pages for the length of the call.
    let pages = unsafe { core::slice::from_raw_parts(pages, count) };
    let status = splhi();
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(Some(AddrSpace(aspace))));
    let mapped = crate::testspace::share(aspace, base, pages, perms, is_uncached);
    splx(status);
    mapped
}

#[cfg(test)]
unsafe fn arch_aspace_copy_in(aspace: usize, addr: usize, src: *const u8, len: usize) -> bool {
    // SAFETY: the caller's slice names these bytes for the length of the call.
    let src = unsafe { core::slice::from_raw_parts(src, len) };
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(Some(AddrSpace(aspace))));
    crate::testspace::fill(aspace, addr, src)
}

#[cfg(test)]
unsafe fn arch_aspace_copy_out(aspace: usize, addr: usize, dst: *mut u8, len: usize) -> bool {
    // SAFETY: the caller's slice names these bytes for the length of the call.
    crate::testspace::read(aspace, addr, unsafe { core::slice::from_raw_parts_mut(dst, len) })
}

#[cfg(test)]
unsafe fn arch_aspace_write(aspace: usize, addr: usize, src: *const u8, len: usize) -> Owned {
    // SAFETY: the caller's slice names these bytes for the length of the call.
    crate::testspace::write(aspace, addr, unsafe { core::slice::from_raw_parts(src, len) })
}

#[cfg(test)]
unsafe fn arch_aspace_fork_pages(from: usize, to: usize, at: usize) -> Forked {
    let status = splhi();
    let forked = crate::testspace::fork_pages(from, to, at);
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(Some(AddrSpace(from))));
    splx(status);
    forked
}

#[cfg(test)]
std::thread_local! {
    /// What [`test_fault`] set: the address, how many copies fault there, and what comes of the page.
    static TEST_FAULT: Cell<(usize, usize, Owned)> = const { Cell::new((0, 0, Owned::Yes)) };
}

/// Have the next `count` copies over the user address `addr` fault there.  Until the last of them
/// [`own_page`] gives `owned` for it.
#[cfg(test)]
pub(crate) fn test_fault(addr: usize, count: usize, owned: Owned) {
    TEST_FAULT.set((addr, count, owned));
}

/// How many of `len` bytes from `addr` on a copy does, and where it faults.
#[cfg(test)]
fn test_copied(addr: usize, len: usize) -> Copied {
    let (fault, count, owned) = TEST_FAULT.get();
    if count == 0 || !(addr..addr + len).contains(&fault) {
        return Copied { done: len, fault: 0 };
    }
    TEST_FAULT.set((fault, count - 1, owned));
    Copied { done: (fault - addr) & !7, fault }
}

#[cfg(test)]
unsafe fn arch_user_copy_in(addr: usize, dst: *mut u8, len: usize) -> Copied {
    let copied = test_copied(addr, len);
    // SAFETY: the user memory of a test is the test's own, and `dst` has room for `len` bytes.
    unsafe { core::ptr::copy_nonoverlapping(addr as *const u8, dst, copied.done) };
    copied
}

#[cfg(test)]
unsafe fn arch_user_copy_out(addr: usize, src: *const u8, len: usize) -> Copied {
    let copied = test_copied(addr, len);
    // SAFETY: the user memory of a test is the test's own, and `src` has `len` bytes.
    unsafe { core::ptr::copy_nonoverlapping(src, addr as *mut u8, copied.done) };
    copied
}

#[cfg(test)]
unsafe fn arch_own_page(addr: usize) -> Owned {
    let status = splhi();
    let loaded = test_loaded_aspace();
    let owned = match TEST_FAULT.get() {
        (fault, 1.., owned) if fault == addr => owned,
        _ => loaded.map_or(Owned::Yes, |aspace| crate::testspace::own_page(aspace.0, addr)),
    };
    splx(status);
    owned
}

#[cfg(test)]
unsafe fn arch_is_user_page(addr: usize) -> bool {
    matches!(TEST_FAULT.get(), (fault, _, Owned::Yes) if fault == addr)
}

/// The number the machine knows `aspace` by, for a test to look at its pages.
#[cfg(test)]
pub(crate) fn test_aspace_number(aspace: AddrSpace) -> usize {
    aspace.0
}

/// The address space this thread's test build has loaded: the one last
/// switched to, or `None` after a free or a switch to the kernel's state, as
/// on the real machine.
#[cfg(test)]
pub fn test_loaded_aspace() -> Option<AddrSpace> {
    TEST_LOADED_ASPACE.with(|loaded| loaded.get())
}

#[cfg(test)]
unsafe fn arch_aspace_free(aspace: usize) {
    assert!(islo(), "a whole address space freed with interrupts masked");
    test_release();
    crate::testspace::free(aspace);
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(None));
}

#[cfg(test)]
unsafe fn arch_aspace_switch(aspace: usize) {
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(Some(AddrSpace(aspace))));
}

#[cfg(test)]
unsafe fn arch_aspace_kernel() {
    test_release();
    TEST_LOADED_ASPACE.with(|loaded| loaded.set(None));
}

#[cfg(test)]
static TEST_FORK_STATE_NEXT: core::sync::atomic::AtomicUsize =
    core::sync::atomic::AtomicUsize::new(1);

#[cfg(test)]
unsafe fn arch_fork_state(_frame: usize) -> usize {
    TEST_FORK_STATE_NEXT.fetch_add(1, core::sync::atomic::Ordering::Relaxed)
}

#[cfg(test)]
unsafe fn arch_fork_state_free(_handle: usize) {
    test_release();
}

#[cfg(test)]
unsafe fn arch_enter_user_state(_handle: usize) {}

/// The trap frame of the host tests, which stands for any machine's: the general
/// registers from the first argument's on, then what else a program has.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(C, align(16))]
pub struct TestFrame {
    pub regs: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub status: u64,
    pub thread: u64,
}

/// The number of words of a [`TestFrame`], which has padding after them.
#[cfg(test)]
const TEST_WORDS: usize = 35;

#[cfg(test)]
unsafe fn arch_user_sp(frame: usize) -> usize {
    // SAFETY: the test gave a frame that lives and that nothing else uses.
    unsafe { (*(frame as *const TestFrame)).sp as usize }
}

/// Registers that tell the stack and their place, by which a test knows them.
#[cfg(test)]
unsafe fn arch_user_registers(stack: usize, registers: *mut UserRegisters) {
    // SAFETY: the caller's array is writable.
    unsafe { registers.write(test_registers(stack)) };
}

#[cfg(test)]
std::thread_local! {
    /// The registers that were set, by the stack.
    static TEST_REGISTERS: core::cell::RefCell<std::collections::BTreeMap<usize, UserRegisters>> =
        const { core::cell::RefCell::new(std::collections::BTreeMap::new()) };
}

#[cfg(test)]
fn test_registers(stack: usize) -> UserRegisters {
    let set = TEST_REGISTERS.with_borrow(|all| all.get(&stack).copied());
    set.unwrap_or(core::array::from_fn(|i| (stack << 8 | i) as u64))
}

#[cfg(test)]
unsafe fn arch_set_user_registers(stack: usize, registers: *const UserRegisters) {
    // SAFETY: the caller's array is readable.
    TEST_REGISTERS.with_borrow_mut(|all| all.insert(stack, unsafe { *registers }));
}

#[cfg(test)]
std::thread_local! {
    /// The stacks whose programs are to do one instruction, and how many returns were to trap.
    static TEST_STEPS: core::cell::RefCell<(std::vec::Vec<usize>, usize)> =
        const { core::cell::RefCell::new((std::vec::Vec::new(), 0)) };
}

#[cfg(test)]
unsafe fn arch_set_user_step(stack: usize) {
    TEST_STEPS.with_borrow_mut(|steps| steps.0.push(stack));
}

#[cfg(test)]
unsafe fn arch_step_user() {
    TEST_STEPS.with_borrow_mut(|steps| steps.1 += 1);
}

/// How often this thread set a program to do one instruction, and how many returns were to trap,
/// since the last call.
#[cfg(test)]
pub(crate) fn take_test_steps() -> (usize, usize) {
    let (stacks, returns) = TEST_STEPS.take();
    (stacks.len(), returns)
}

#[cfg(test)]
unsafe fn arch_user_links(context: *const UserContext) -> Links {
    // SAFETY: the context is a frame of a test, or a copy of one.
    let frame = unsafe { &*context.cast::<TestFrame>() };
    let [fp, lr] = [frame.regs[29], frame.regs[30]].map(|word| word as usize);
    Links { pc: frame.pc as usize, lr, fp }
}

#[cfg(test)]
unsafe fn arch_note_enter(
    frame: usize,
    kept: *mut UserContext,
    handler: usize,
    sp: usize,
    len: usize,
) {
    // SAFETY: as for `arch_user_sp`, and the context is the caller's and has room.
    unsafe {
        kept.cast::<[u64; TEST_WORDS]>().write(*(frame as *const [u64; TEST_WORDS]));
        let frame = frame as *mut TestFrame;
        (*frame).regs = [0; 31];
        (*frame).regs[0] = sp as u64;
        (*frame).regs[1] = len as u64;
        (*frame).sp = sp as u64;
        (*frame).pc = handler as u64;
        (*frame).status = 0;
    }
}

#[cfg(test)]
unsafe fn arch_note_leave(frame: usize, kept: *const UserContext) -> u64 {
    // SAFETY: as for `arch_note_enter`, which wrote the context.
    unsafe {
        *(frame as *mut [u64; TEST_WORDS]) = kept.cast::<[u64; TEST_WORDS]>().read();
        (*(frame as *const TestFrame)).regs[0]
    }
}

#[cfg(test)]
unsafe fn arch_fp_save(state: *mut FpState) {
    // SAFETY: the caller's state is writable.
    unsafe { state.write(TEST_FP.get()) };
}

#[cfg(test)]
unsafe fn arch_fp_load(state: *const FpState) {
    // SAFETY: the caller's state is readable.
    TEST_FP.set(unsafe { state.read() });
}

/// Fill the registers this thread's programs compute with, as a program would.
#[cfg(test)]
pub(crate) fn set_fp_for_test(word: u64) {
    TEST_FP.set(FpState([word; FP_WORDS]));
}

/// What [`set_fp_for_test`] filled the registers with, or `None` when they differ.
#[cfg(test)]
pub(crate) fn fp_for_test() -> Option<u64> {
    let words = TEST_FP.get().0;
    words.iter().all(|&word| word == words[0]).then_some(words[0])
}

/// Run `f` when this thread next enters a program with [`enter_user_args`] or [`user_start`],
/// before the unwinding that ends the call there frees anything.
#[cfg(test)]
pub fn at_test_entry(f: impl FnOnce() + 'static) {
    TEST_ENTRY.set(Some(std::boxed::Box::new(f)));
}

/// What a call that enters a program unwinds with in a test, which has no program to go to:
/// the arguments of [`enter_user_args`] or [`user_start`], and whether interrupts were
/// masked.  They are enabled for the unwinding, as they are in user mode.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TestEntered {
    pub entry: usize,
    pub sp: usize,
    pub argc: usize,
    pub argv: usize,
    pub thread: usize,
    pub masked: bool,
}

#[cfg(test)]
unsafe fn arch_enter_user_args(entry: usize, sp: usize, argc: usize, argv: usize, thread: usize) {
    if let Some(f) = TEST_ENTRY.take() {
        f();
    }
    let entered = TestEntered { entry, sp, argc, argv, thread, masked: TEST_MASKED.replace(false) };
    std::panic::resume_unwind(crate::testalloc::unlimited(|| std::boxed::Box::new(entered)));
}

#[cfg(test)]
unsafe fn arch_user_start(_frame: usize, entry: usize, sp: usize, argc: usize, argv: usize) {
    // SAFETY: in a test this enters nothing.
    unsafe { arch_enter_user_args(entry, sp, argc, argv, 0) };
}

/// Mask interrupts, returning their previous state.
pub fn splhi() -> IntrStatus {
    let enabled = unsafe { arch_splhi() };
    if enabled { IntrStatus::Enabled } else { IntrStatus::Disabled }
}

/// Set interrupts to `status`.
pub fn splx(status: IntrStatus) {
    unsafe { arch_splx(matches!(status, IntrStatus::Enabled)) };
}

/// Return whether interrupts are enabled.
pub fn islo() -> bool {
    unsafe { arch_islo() }
}

/// The number of the CPU running the kernel.
pub fn cpu_id() -> usize {
    unsafe { arch_cpu_id() }
}

/// The counter behind [`monotonic_ns`], which all CPUs share, in steps of the machine's own.  It
/// is cheap to read, and may be read a little ahead of the instructions before it.
pub fn counter() -> u64 {
    // SAFETY: reads a counter, which has no preconditions.
    unsafe { arch_counter() }
}

/// The nanoseconds that `steps` of [`counter`] take.
pub fn counter_to_ns(steps: u64) -> u64 {
    // SAFETY: only calculates.
    unsafe { arch_counter_to_ns(steps) }
}

/// The machine's monotonic clock in nanoseconds, the time the timed sleeps
/// take their deadlines from.  A machine with no timer reports 0.
pub fn monotonic_ns() -> u64 {
    unsafe { arch_monotonic_ns() }
}

/// Make a context that starts `entry` on the kernel stack `stack`, ready
/// for [`switch`] to load into it the first time the process runs.
pub fn context_new(ctx: &mut ArchContext, stack: KStackHandle, entry: extern "C" fn() -> !) {
    // SAFETY: the context belongs to the caller, which no process has been
    // switched to yet, and the stack is a slot the machine allocated and has
    // not released.
    unsafe { arch_context_new(ctx, stack.0, entry) };
}

/// Allocate a kernel stack, or `None` when the machine has none left.
pub fn kstack_alloc() -> Option<KStackHandle> {
    let slot = unsafe { arch_kstack_alloc() };
    if slot == NO_STACK { None } else { Some(KStackHandle(slot)) }
}

/// Return a kernel stack from [`kstack_alloc`] to the machine.  Nothing may
/// run on the stack once this returns.
pub fn kstack_release(stack: KStackHandle) {
    // SAFETY: the slot came from kstack_alloc and has not been released.
    unsafe { arch_kstack_release(stack.0) };
}

/// Suspend the running context into `save` and resume `next` on return.
///
/// # Safety
/// Both pointers must name contexts that live until the switch completes,
/// and interrupts must be masked across the switch.
pub unsafe fn switch(save: *mut ArchContext, next: *const ArchContext) {
    // SAFETY: as the function's safety comment says.
    unsafe { arch_switch(save, next) };
}

/// Wait for an interrupt.  The wait ends when an interrupt becomes pending,
/// even while interrupts are masked: on aarch64 `wfi` wakes on a pending
/// interrupt whatever the mask says.  The caller unmasks interrupts after
/// the wait returns, so the pending handler can run.  The scheduler idles
/// with interrupts masked this way: a wakeup that lands between the last
/// run-queue pick and the wait still ends the wait, and the handler runs
/// before the next pick, so no wakeup is lost.
pub fn idle() {
    unsafe { arch_idle() };
}

/// Interrupt the CPU `cpu`, which runs the scheduler, or this one once it takes interrupts, so that it looks at the
/// run queue or at its reschedule mark.  The interrupt ends an [`idle`] and does nothing else,
/// but every interrupt returns through [`preempt_check`](crate::proc::preempt_check).  What this
/// CPU wrote before is there for the other when it takes the interrupt.  Takes no lock, since the
/// caller holds that of the process table.
pub fn interrupt_cpu(cpu: usize) {
    unsafe { arch_interrupt_cpu(cpu) };
}

/// Make an empty user address space, or `None` when the machine has none
/// left.
pub fn aspace_make() -> Option<AddrSpace> {
    let aspace = unsafe { arch_aspace_make() };
    if aspace == NO_AS { None } else { Some(AddrSpace(aspace)) }
}

/// Map zeroed pages for `[base, base + len)` in `aspace` with `perms`, which do not
/// execute, or `false` when the machine cannot map the range.  Text comes by
/// [`aspace_share`].
pub fn aspace_map(
    aspace: AddrSpace,
    base: usize,
    len: usize,
    perms: crate::segment::Perms,
) -> bool {
    // SAFETY: the handle came from aspace_make and has not been freed.
    unsafe { arch_aspace_map(aspace.0, base, len, perms) }
}

/// What the machine returns when it has no page.
pub const NO_PAGE: u64 = u64::MAX;

/// Allocate a zeroed page that belongs to no address space, and return its physical
/// address, or `None` when there is none left.
pub fn page_alloc() -> Option<u64> {
    // SAFETY: the page is the caller's until page_free.
    let page = unsafe { arch_page_alloc() };
    (page != NO_PAGE).then_some(page)
}

/// Free `page`, which [`page_alloc`] gave and no address space maps any more.
pub fn page_free(page: u64) {
    // SAFETY: the caller says that nothing uses the page.
    unsafe { arch_page_free(page) };
}

/// Write `src` at `offset` in `page`, which [`page_alloc`] gave and no address space maps
/// yet.  The bytes must fit there.
pub fn page_write(page: u64, offset: usize, src: &[u8]) {
    assert!(offset + src.len() <= crate::mem::PAGE_SIZE_4K, "arch: a write past a page");
    // SAFETY: the page is the caller's alone, and the slice names the bytes for the length
    // of the call.
    unsafe { arch_page_write(page, offset, src.as_ptr(), src.len()) };
}

/// Have every CPU see what was written in `pages`, which [`page_alloc`] gave, as the
/// instructions there, once it has next entered user mode.  This is done after the last
/// write and before an address space maps them to execute.
pub fn pages_to_text(pages: &[u64]) {
    // SAFETY: the pages are the caller's, and the slice names them for the length of the
    // call.
    unsafe { arch_pages_to_text(pages.as_ptr(), pages.len()) };
}

/// Map `pages`, which [`page_alloc`] gave or, when `is_uncached`, which are the memory
/// of a device, one after the other from `base` up in
/// `aspace`, or map none and return `false` when the machine cannot.  `aspace` doesn't
/// own them: a copy of it does not have them, and [`aspace_unmap`] and
/// [`aspace_free`] don't free them.  Those to execute can't be written, and
/// [`pages_to_text`] comes first.
pub fn aspace_share(
    aspace: AddrSpace,
    base: usize,
    pages: &[u64],
    perms: crate::segment::Perms,
    is_uncached: bool,
) -> bool {
    // SAFETY: the handle came from aspace_make and has not been freed, and the slice
    // names the pages for the length of the call.
    unsafe { arch_aspace_share(aspace.0, base, pages.as_ptr(), pages.len(), perms, is_uncached) }
}

/// Unmap the pages for `[base, base + len)` in `aspace`, or `false` when
/// the machine cannot unmap the range.
pub fn aspace_unmap(aspace: AddrSpace, base: usize, len: usize) -> bool {
    // SAFETY: the handle came from aspace_make and has not been freed.
    unsafe { arch_aspace_unmap(aspace.0, base, len) }
}

/// Copy `src` into `aspace` at the user address `addr`, or `false` when the
/// range is not mapped in `aspace`.
pub fn aspace_copy_in(aspace: AddrSpace, addr: usize, src: &[u8]) -> bool {
    // SAFETY: the handle came from aspace_make and has not been freed, and
    // the slice names the bytes this function may read for the length of the
    // call.
    unsafe { arch_aspace_copy_in(aspace.0, addr, src.as_ptr(), src.len()) }
}

/// Copy what `aspace` has at the user address `addr` into `dst`, or give `false` when the range is
/// not mapped there or is a device's.  A process may run in the space meanwhile, and write what is
/// copied.  This leaves loaded what was.  Interrupts are masked for as long as it takes.
pub fn aspace_copy_out(aspace: AddrSpace, addr: usize, dst: &mut [u8]) -> bool {
    // SAFETY: the handle came from aspace_make and has not been freed, and the slice names the
    // bytes this may write for the length of the call.
    unsafe { arch_aspace_copy_out(aspace.0, addr, dst.as_mut_ptr(), dst.len()) }
}

/// Write `src` at the user address `addr` of `aspace`, all in one page, for a debugger.  The page
/// is the space's own first, as [`own_page`] says, and so is one of text, which no other space sees
/// the change of.  A device's memory is refused.  A process may run in the space meanwhile, unless
/// it is text that is written.
/// This leaves loaded what was.  Interrupts are masked for as long as it takes.
pub fn aspace_write(aspace: AddrSpace, addr: usize, src: &[u8]) -> Owned {
    // SAFETY: as for `aspace_copy_in`.
    unsafe { arch_aspace_write(aspace.0, addr, src.as_ptr(), src.len()) }
}

/// Map the next pages of `from`, from the address `at` up, in `to` too, which has none
/// there, but for those of [`aspace_share`].  Those that `from` may write are copied when
/// either space first writes them, as [`own_page`] says, so each space sees only what it
/// writes itself.
/// One call takes a fixed number of pages at most, with interrupts masked, and leaves
/// `from` loaded.  Nothing may be mapped or unmapped in either space until the last call.  Other
/// processes may run in `from` and write there: each page is copied as it is when it loses its
/// write permission.  What a call that
/// fails has mapped is in `to`, to be freed with it, and `from` can write what it could.
pub fn aspace_fork_pages(from: AddrSpace, to: AddrSpace, at: usize) -> Forked {
    // SAFETY: the handles came from aspace_make and have not been freed.
    unsafe { arch_aspace_fork_pages(from.0, to.0, at) }
}

/// Have the page that holds the user address `addr` be written by the running process,
/// whose space is loaded: one that a fork left in other spaces too is copied, or taken
/// over when no other has it any more.  It stays so until the process forks again.
pub fn own_page(addr: usize) -> Owned {
    // SAFETY: the caller runs with the process's address space loaded.
    unsafe { arch_own_page(addr) }
}

/// Whether the space that is loaded has a page at the user address `addr` now.  A read that found
/// none there is made again if so: while a page is [copied](own_page) or moved for a neighbour of the
/// running process, there is none for a moment.
pub fn is_user_page(addr: usize) -> bool {
    // SAFETY: this only looks.
    unsafe { arch_is_user_page(addr) }
}

/// Copy from the user address `addr` into `dst`, until a fault.  The address is in the space
/// that is loaded.  The machine allows the copy what it allows the program.
pub fn user_copy_in(addr: usize, dst: &mut [u8]) -> Copied {
    // SAFETY: the slice names the bytes this may write, and a fault on user memory ends the copy.
    unsafe { arch_user_copy_in(addr, dst.as_mut_ptr(), dst.len()) }
}

/// Copy `src` to the user address `addr`, until a fault.  The address is in the space that is
/// loaded.  The machine allows the copy what it allows the program.
pub fn user_copy_out(addr: usize, src: &[u8]) -> Copied {
    // SAFETY: the slice names the bytes this reads, and a fault on user memory ends the copy.
    unsafe { arch_user_copy_out(addr, src.as_ptr(), src.len()) }
}

/// Free `aspace` with every page and table it owns, a fixed number at most in
/// each stretch with interrupts masked, for a caller that has them enabled.
/// Nothing may use the handle afterwards.  No user address space is loaded when this returns, so
/// a caller that goes back to user mode switches to its own first.
pub fn aspace_free(aspace: AddrSpace) {
    // SAFETY: the handle came from aspace_make and has not been freed.
    unsafe { arch_aspace_free(aspace.0) };
}

/// Switch to `aspace`: user addresses translate through it from here on,
/// until the next switch.
pub fn aspace_switch(aspace: AddrSpace) {
    // SAFETY: the handle came from aspace_make and has not been freed.
    unsafe { arch_aspace_switch(aspace.0) };
}

/// Switch the machine to the kernel's address-space state: no user address
/// space is loaded and user addresses fault.  Interrupts must be masked.  The scheduler calls
/// this after each switch back from a process.
pub fn aspace_kernel() {
    // SAFETY: the machine state is the kernel's own, and the caller masks
    // interrupts across the switch.
    unsafe { arch_aspace_kernel() };
}

/// Enter the user mode at the user address `entry`, with the user stack
/// pointer `sp`, starting the program with `argc` arguments: the machine
/// holds the argument count in x0 and the user address of the (pointer,
/// length) pair array in x1, the thread pointer is `thread`, and every other register is cleared.
/// This never returns to the caller: the machine runs user code until an
/// exception takes it back to the kernel, which returns through the trap
/// frame.
///
/// # Safety
/// The process's user address space must be the one loaded, and `entry`,
/// `sp` and the pair array at `argv` must name addresses mapped in it.
pub unsafe fn enter_user_args(entry: usize, sp: usize, argc: usize, argv: usize, thread: usize) {
    fp_clear();
    // SAFETY: as the function's safety comment says.
    unsafe { arch_enter_user_args(entry, sp, argc, argv, thread) };
}

/// Change `frame`, the machine's handle to the trap frame of the running process's current system
/// call, so that the return from the call starts a program as [`enter_user_args`] does, once
/// `argc` has been written as the call's result.  Nothing of the program that made the call is
/// left in the registers.
pub fn user_start(frame: usize, entry: usize, sp: usize, argc: usize, argv: usize) {
    fp_clear();
    // SAFETY: as for `user_sp`.
    unsafe { arch_user_start(frame, entry, sp, argc, argv) };
}

/// Make the saved user state a child of the running process starts from:
/// the machine's copy of the trap frame the handle `frame` — the
/// machine's opaque handle to the trap frame of the process's current
/// system call — names, with the call's return value zeroed, so the child
/// returns from the call with 0, or [`NO_FORK_STATE`] when the machine has
/// none left.
pub fn fork_state(frame: usize) -> Option<usize> {
    // SAFETY: `frame` is the machine's handle to the running process's
    // current system call's trap frame, which the machine's trap path
    // keeps valid for the length of the call, and the machine copies the
    // frame into the saved state, so the handle need not name a frame
    // once this returns.
    let handle = unsafe { arch_fork_state(frame) };
    if handle == NO_FORK_STATE { None } else { Some(handle) }
}

/// Free the saved user state `handle` names, when the child that would
/// have run it was not made.  Nothing may use the handle afterwards.
pub fn fork_state_free(handle: usize) {
    // SAFETY: the handle came from fork_state and has not been freed.
    unsafe { arch_fork_state_free(handle) };
}

/// Enter the user mode from the saved user state `handle`: the machine
/// loads the state's registers, frees the state, and returns to the user
/// program through them.  This never returns to the caller.
///
/// # Safety
/// The process's user address space must be the one loaded, and `handle`
/// must name a state [`fork_state`] made and not yet freed.
pub unsafe fn enter_user_state(handle: usize) {
    // SAFETY: as the function's safety comment says.
    unsafe { arch_enter_user_state(handle) };
}

/// Copy the running program's floating-point and vector registers to `state`.
pub fn fp_save(state: &mut FpState) {
    // SAFETY: the state is the caller's alone.
    unsafe { arch_fp_save(state) };
}

/// Have the running program's floating-point and vector registers be `state`.
pub fn fp_load(state: &FpState) {
    // SAFETY: the kernel holds nothing in these registers.
    unsafe { arch_fp_load(state) };
}

/// Have the running program's floating-point and vector registers be those a program
/// starts with.
pub fn fp_clear() {
    fp_load(&NEW_FP_STATE);
}

/// The user stack pointer in `frame`, the machine's handle to the trap frame of the
/// running process's current entry to the kernel from user mode.
pub fn user_sp(frame: usize) -> usize {
    // SAFETY: the machine's trap path gave the handle, whose frame it keeps until it
    // returns to user mode.
    unsafe { arch_user_sp(frame) }
}

/// The registers a debugger sees of a program: x0 to x30, the stack pointer, the program counter
/// and the processor's state.
pub type UserRegisters = [u64; 34];

/// The registers that the program of the process with the kernel stack `stack` had when it last
/// entered the kernel.  The process has been in user mode since its stack was given or its program
/// loaded, no CPU has it, and none may run it during the call.
pub fn user_registers(stack: KStackHandle) -> UserRegisters {
    let mut registers = [0; _];
    // SAFETY: the slot came from kstack_alloc and has not been released, the caller says that a
    // trap frame is at its top, and the array is this function's own.
    unsafe { arch_user_registers(stack.0, &mut registers) };
    registers
}

/// Have the program of the process with the kernel stack `stack` go on with `registers`, of whose
/// last only the flags that a comparison sets are taken.  The process is as for
/// [`user_registers`], and about to return to its program.
pub fn set_user_registers(stack: KStackHandle, registers: &UserRegisters) {
    // SAFETY: as for `user_registers`.
    unsafe { arch_set_user_registers(stack.0, registers) };
}

/// Have the program of the process with the kernel stack `stack` do one instruction when it goes
/// on, if [`step_user`] is called before each return to it.  The process is as for
/// [`set_user_registers`].
pub fn set_user_step(stack: KStackHandle) {
    // SAFETY: as for `user_registers`.
    unsafe { arch_set_user_step(stack.0) };
}

/// Have the return to user mode that comes next trap after one instruction, or at once when the
/// program has done the one that [`set_user_step`] allowed.  Interrupts are masked and stay so.
pub fn step_user() {
    // SAFETY: the next entry from user mode ends it, and the kernel itself is never stepped.
    unsafe { arch_step_user() };
}

/// Where the program is that the machine's handle `frame` belongs to.
pub fn user_links(frame: usize) -> Links {
    // SAFETY: as for `user_sp`, and a frame is laid out as a context.
    unsafe { arch_user_links(frame as *const UserContext) }
}

/// Where the program was whose registers [`note_enter`] kept in `kept`.
pub fn kept_links(kept: &UserContext) -> Links {
    // SAFETY: the context lives, and any words in it are registers.
    unsafe { arch_user_links(kept) }
}

/// Keep the user context `frame` holds in `kept`, and change it so that the return to
/// user mode enters `handler` in the state a program starts in, but with its thread
/// register as it was, with the stack pointer `sp` and the arguments `sp` and `len`.
/// The handler may be any address: a bad one faults in user mode.
pub fn note_enter(frame: usize, kept: &mut UserContext, handler: usize, sp: usize, len: usize) {
    // SAFETY: as for `user_sp`, and `kept` is the caller's alone.
    unsafe { arch_note_enter(frame, kept, handler, sp, len) };
}

/// Put the user context `kept`, which [`note_enter`] filled, back into `frame`, and
/// return what its result register holds, for a call that writes its result there after.
pub fn note_leave(frame: usize, kept: &UserContext) -> u64 {
    // SAFETY: as for `note_enter`.
    unsafe { arch_note_leave(frame, kept) }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A debugger has the status register before the control register, and the machine after it.
    #[test]
    fn a_debugger_has_the_status_first() {
        let words = core::array::from_fn(|i| i as u64);
        let state = FpState::from_words(&words);
        assert_eq!((state.0[..64] == words[..64], &state.0[64..]), (true, &[65, 64][..]));
        assert!((0..FP_WORDS).all(|i| state.word(i) == words[i]));
    }
}
