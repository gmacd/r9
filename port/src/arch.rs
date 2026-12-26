//! The machine interface: the functions portable code needs from the
//! machine, starting with interrupt masking and the scheduler's context
//! switches.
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

use core::ptr::NonNull;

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

/// An allocated kernel stack, as the machine's pointer type.  Portable code
/// never looks inside or dereferences it; it only holds a [`KStackHandle`]
/// and passes it back to the machine.
pub struct KStack;

/// A handle to an allocated kernel stack, safe to hold in the process table.
/// The machine creates the stack and owns its memory; the handle only carries
/// the machine's pointer around, and portable code never dereferences it, so
/// it is `Send` and `Sync` and can sit in a `static` behind the table lock.
#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(transparent)]
pub struct KStackHandle(NonNull<KStack>);

// SAFETY: the handle carries a machine pointer that portable code never
// dereferences; the machine owns the stack and guarantees it outlives the
// handle, and the table is only touched under its lock.
unsafe impl Send for KStackHandle {}
// SAFETY: as above; sharing a handle is just copying the pointer, which
// portable code never uses to reach the stack.
unsafe impl Sync for KStackHandle {}

impl KStackHandle {
    /// A handle to the kernel stack at the machine's pointer.
    pub(crate) const fn new(ptr: NonNull<KStack>) -> KStackHandle {
        KStackHandle(ptr)
    }

    /// The machine's pointer to the stack, for passing back to the machine.
    pub(crate) fn ptr(self) -> *mut KStack {
        self.0.as_ptr()
    }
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
    fn arch_context_new(ctx: *mut ArchContext, stack: *mut KStack, entry: extern "C" fn() -> !);
    fn arch_switch(save: *mut ArchContext, next: *const ArchContext);
    fn arch_kstack_alloc() -> *mut KStack;
    fn arch_kstack_release(stack: *mut KStack);
    fn arch_idle();
}

#[cfg(test)]
use core::cell::Cell;

#[cfg(test)]
std::thread_local! {
    static TEST_MASKED: Cell<bool> = const { Cell::new(false) };
    static TEST_CPU_ID: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
unsafe fn arch_splhi() -> bool {
    TEST_MASKED.with(|masked| !masked.replace(true))
}

#[cfg(test)]
unsafe fn arch_splx(enabled: bool) {
    TEST_MASKED.with(|masked| masked.set(!enabled));
}

#[cfg(test)]
unsafe fn arch_islo() -> bool {
    TEST_MASKED.with(|masked| !masked.get())
}

/// Set the CPU number this thread's test build reports, for tests of code
/// that reads [`cpu_id`].
#[cfg(test)]
pub fn set_test_cpu_id(id: usize) {
    TEST_CPU_ID.with(|cpu| cpu.set(id));
}

#[cfg(test)]
unsafe fn arch_cpu_id() -> usize {
    TEST_CPU_ID.with(|cpu| cpu.get())
}

#[cfg(test)]
unsafe fn arch_context_new(
    _ctx: *mut ArchContext,
    _stack: *mut KStack,
    _entry: extern "C" fn() -> !,
) {
}

#[cfg(test)]
unsafe fn arch_switch(_save: *mut ArchContext, _next: *const ArchContext) {}

#[cfg(test)]
static TEST_KSTACK_COUNT: core::sync::atomic::AtomicUsize = core::sync::atomic::AtomicUsize::new(0);

#[cfg(test)]
unsafe fn arch_kstack_alloc() -> *mut KStack {
    let count = TEST_KSTACK_COUNT.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
    (count as u64 + 1) as *mut KStack
}

#[cfg(test)]
unsafe fn arch_kstack_release(_stack: *mut KStack) {}

#[cfg(test)]
unsafe fn arch_idle() {}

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

/// Make a context that starts `entry` on the kernel stack `stack`, ready
/// for [`switch`] to load into it the first time the process runs.
pub fn context_new(ctx: &mut ArchContext, stack: KStackHandle, entry: extern "C" fn() -> !) {
    // SAFETY: the context belongs to the caller, which no process has been
    // switched to yet, and the stack is a live allocation from kstack_alloc.
    unsafe { arch_context_new(ctx, stack.ptr(), entry) };
}

/// Allocate a kernel stack, or `None` when the machine has none left.
pub fn kstack_alloc() -> Option<KStackHandle> {
    NonNull::new(unsafe { arch_kstack_alloc() }).map(KStackHandle::new)
}

/// Return a kernel stack from [`kstack_alloc`] to the machine.  Nothing may
/// run on the stack once this returns.
pub fn kstack_release(stack: KStackHandle) {
    // SAFETY: the pointer came from kstack_alloc and has not been released.
    unsafe { arch_kstack_release(stack.ptr()) };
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

/// Wait for an interrupt.  The machine enables interrupts around the wait,
/// so a masked scheduler still wakes on the next timer tick or console byte.
pub fn idle() {
    unsafe { arch_idle() };
}
