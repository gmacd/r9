//! The scheduler's machine interface: the `arch_*` functions that
//! [`port::proc`] calls for context creation and switching, kernel stacks
//! and idle, implemented over this machine's [`swtch`](crate::swtch) and
//! [`kstack`](crate::kstack).
//!
//! A [`port::arch::KStack`] is opaque to the portable code, which only
//! passes the pointer back and forth; here it is a pointer to the
//! heap-allocated [`kstack::KStack`] that `arch_kstack_alloc` made, so
//! `arch_context_new` can read the stack's top from it and
//! `arch_kstack_release` can free it.
//!
//! A [`port::arch::ArchContext`] is the same story: the portable code only
//! moves the bytes, and here they are a [`swtch::Label`], written and read
//! through the pointer.

use core::arch::asm;
use core::ptr::null_mut;

use crate::{kstack, swtch};

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_context_new(
    ctx: *mut port::arch::ArchContext,
    stack: *mut port::arch::KStack,
    entry: extern "C" fn() -> !,
) {
    // SAFETY: the stack pointer came from arch_kstack_alloc and names a
    // live kstack::KStack until arch_kstack_release.
    let stack = unsafe { &*stack.cast::<kstack::KStack>() };
    let label = swtch::Label::new(stack.top() as u64, entry);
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
pub unsafe extern "Rust" fn arch_kstack_alloc() -> *mut port::arch::KStack {
    match kstack::alloc() {
        Ok(stack) => alloc::boxed::Box::into_raw(alloc::boxed::Box::new(stack)).cast(),
        Err(_) => null_mut(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_kstack_release(stack: *mut port::arch::KStack) {
    // SAFETY: the pointer came from arch_kstack_alloc and has not been
    // released; nothing runs on the stack once free returns.
    let mut boxed = unsafe { alloc::boxed::Box::from_raw(stack.cast::<kstack::KStack>()) };
    boxed.free();
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_idle() {
    // SAFETY: wfi waits for an interrupt with no side effects beyond
    // waiting.
    unsafe { asm!("wfi", options(nomem, preserves_flags)) };
}
