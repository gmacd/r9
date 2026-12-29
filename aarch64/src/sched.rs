//! The scheduler's machine interface: the `arch_*` functions that
//! [`port::proc`] calls for context creation and switching, kernel stacks,
//! idle and calling another CPU, implemented over this machine's [`swtch`](crate::swtch) and
//! [`kstack`](crate::kstack).
//!
//! A kernel stack is a slot in [`kstack`](crate::kstack)'s fixed region,
//! and the portable code carries the slot by number:
//! `arch_kstack_alloc` allocates the stack and returns its number,
//! `arch_context_new` reads the slot's stack top to build the first
//! context, and `arch_kstack_release` frees the slot's stack.
//!
//! A [`port::arch::ArchContext`] is the same story: the portable code only
//! moves the bytes, and here they are a [`swtch::Label`], written and read
//! through the pointer.

use core::arch::asm;

use crate::{gic, kstack, swtch};

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_context_new(
    ctx: *mut port::arch::ArchContext,
    stack: usize,
    entry: extern "C" fn() -> !,
) {
    let label = swtch::Label::new(kstack::slot_top(stack) as u64, entry);
    // SAFETY: the context pointer names the new process's ArchContext,
    // which no one has switched to yet, and a Label fits inside it.
    unsafe { ctx.cast::<swtch::Label>().write(label) };
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_switch(
    save: *mut port::arch::ArchContext,
    next: *const port::arch::ArchContext,
) {
    // SAFETY: both pointers name contexts that live until the switch
    // completes, and the caller masks interrupts across the switch.
    unsafe { swtch::swtch(save.cast::<swtch::Label>(), next.cast::<swtch::Label>()) };
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_kstack_alloc() -> usize {
    match kstack::alloc_slot() {
        Ok(idx) => idx,
        Err(_) => port::arch::NO_STACK,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_kstack_release(stack: usize) {
    kstack::free_slot(stack);
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_idle() {
    // SAFETY: wfi waits for an interrupt with no side effects beyond
    // waiting.
    unsafe { asm!("wfi", options(nomem, preserves_flags)) };
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_interrupt_cpu(cpu: usize) {
    gic::interrupt_cpu(cpu);
}
