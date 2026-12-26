//! This kernel's machine interface.  Interrupts are not wired up yet, so
//! these stubs report interrupts as disabled and do nothing.  One CPU runs,
//! so the CPU number is 0.
//!
//! The scheduler's machine interface is not implemented here yet: each of
//! its functions panics if called.

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splhi() -> bool {
    false
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_splx(_enabled: bool) {}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_islo() -> bool {
    false
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_cpu_id() -> usize {
    0
}

/// Make a context that starts `entry` on a new kernel stack.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_context_new(
    _ctx: *mut port::arch::ArchContext,
    _stack: usize,
    _entry: extern "C" fn() -> !,
) {
    panic!("riscv64: context creation is not implemented");
}

/// Suspend the running context into `save` and resume `next` on return.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_switch(
    _save: *mut port::arch::ArchContext,
    _next: *const port::arch::ArchContext,
) {
    panic!("riscv64: context switch is not implemented");
}

/// Allocate a kernel stack, or [`port::arch::NO_STACK`] when the machine
/// has none left.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_kstack_alloc() -> usize {
    panic!("riscv64: kernel stacks are not implemented");
}

/// Return a kernel stack from [`arch_kstack_alloc`] to the machine.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_kstack_release(_stack: usize) {
    panic!("riscv64: kernel stacks are not implemented");
}

/// Wait for an interrupt.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_idle() {
    panic!("riscv64: idle is not implemented");
}

/// The machine's monotonic clock: this machine has no timer yet, so it
/// reports 0.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_monotonic_ns() -> u64 {
    0
}
