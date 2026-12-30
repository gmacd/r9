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

/// Interrupt another CPU.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_interrupt_cpu(_cpu: usize) {
    panic!("riscv64: other cpus are not implemented");
}

/// The machine's monotonic clock: this machine has no timer yet, so it
/// reports 0.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_monotonic_ns() -> u64 {
    0
}

/// The counter behind the monotonic clock, which this machine does not read yet.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_counter() -> u64 {
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_counter_to_ns(_steps: u64) -> u64 {
    0
}

/// Make a user address space, or [`port::arch::NO_AS`] when the machine
/// has none left.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_make() -> usize {
    panic!("riscv64: address spaces are not implemented");
}

/// Map `perms` over the address space's user range at `base`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_map(
    _aspace: usize,
    _base: usize,
    _len: usize,
    _perms: port::segment::Perms,
) -> bool {
    panic!("riscv64: address spaces are not implemented");
}

/// Unmap the address space's user range at `base`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_unmap(_aspace: usize, _base: usize, _len: usize) -> bool {
    panic!("riscv64: address spaces are not implemented");
}

/// Allocate a zeroed page that no address space maps, or [`port::arch::NO_PAGE`].
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_page_alloc() -> u64 {
    panic!("riscv64: address spaces are not implemented");
}

/// Free a page [`arch_page_alloc`] gave.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_page_free(_page: u64) {
    panic!("riscv64: address spaces are not implemented");
}

/// Write `len` bytes from the kernel's `src` at `offset` in a page [`arch_page_alloc`] gave.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_page_write(
    _page: u64,
    _offset: usize,
    _src: *const u8,
    _len: usize,
) {
    panic!("riscv64: address spaces are not implemented");
}

/// Have every CPU see the instructions written in the `count` pages at `pages`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_pages_to_text(_pages: *const u64, _count: usize) {
    panic!("riscv64: address spaces are not implemented");
}

/// Map the `count` pages at `pages` into the address space at `base`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_share(
    _aspace: usize,
    _base: usize,
    _pages: *const u64,
    _count: usize,
    _perms: port::segment::Perms,
    _is_uncached: bool,
) -> bool {
    panic!("riscv64: address spaces are not implemented");
}

/// Copy `len` bytes from the kernel's `src` into the address space's user
/// address `addr`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_copy_in(
    _aspace: usize,
    _addr: usize,
    _src: *const u8,
    _len: usize,
) -> bool {
    panic!("riscv64: address spaces are not implemented");
}

/// Copy `len` bytes at the address space's user address `addr` to the kernel's `dst`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_copy_out(
    _aspace: usize,
    _addr: usize,
    _dst: *mut u8,
    _len: usize,
) -> bool {
    panic!("riscv64: address spaces are not implemented");
}

/// Write `len` bytes from the kernel's `src` at the address space's user address `addr`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_write(
    _aspace: usize,
    _addr: usize,
    _src: *const u8,
    _len: usize,
) -> port::arch::Owned {
    panic!("riscv64: address spaces are not implemented");
}

/// Map the next pages of one address space, from an address up, in another too.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_fork_pages(
    _from: usize,
    _to: usize,
    _at: usize,
) -> port::arch::Forked {
    panic!("riscv64: address spaces are not implemented");
}

/// Have the page at the user address `addr` be written by the running process.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_own_page(_addr: usize) -> port::arch::Owned {
    panic!("riscv64: address spaces are not implemented");
}

/// Whether the space that is loaded has a page at the user address `addr`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_is_user_page(_addr: usize) -> bool {
    panic!("riscv64: address spaces are not implemented");
}

/// Copy from the user address `addr` to the kernel's `dst`, until a fault.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_copy_in(
    _addr: usize,
    _dst: *mut u8,
    _len: usize,
) -> port::arch::Copied {
    panic!("riscv64: address spaces are not implemented");
}

/// Copy from the kernel's `src` to the user address `addr`, until a fault.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_copy_out(
    _addr: usize,
    _src: *const u8,
    _len: usize,
) -> port::arch::Copied {
    panic!("riscv64: address spaces are not implemented");
}

/// Free the address space and the pages mapped in it.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_free(_aspace: usize) {
    panic!("riscv64: address spaces are not implemented");
}

/// Load the address space's root table so user addresses translate through
/// it from here on.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_switch(_aspace: usize) {
    panic!("riscv64: address spaces are not implemented");
}

/// Switch the machine to the kernel's address-space state.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_kernel() {
    panic!("riscv64: address spaces are not implemented");
}

/// Enter the user mode at the user address `entry` with the user stack
/// pointer `sp`, giving the program its arguments.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user_args(
    _entry: usize,
    _sp: usize,
    _argc: usize,
    _argv: usize,
    _thread: usize,
) {
    panic!("riscv64: user mode is not implemented");
}

/// Have the return from the system call with the trap frame `frame` start a program.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_start(
    _frame: usize,
    _entry: usize,
    _sp: usize,
    _argc: usize,
    _argv: usize,
) {
    panic!("riscv64: user mode is not implemented");
}

/// Make the saved user state a child of a fork starts from: the machine's
/// copy of the trap frame the handle `frame` — the machine's opaque handle
/// to the current system call's trap frame — names, with the call's
/// return value zeroed.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fork_state(_frame: usize) -> usize {
    panic!("riscv64: fork is not implemented");
}

/// Free the saved user state `handle` names.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fork_state_free(_handle: usize) {
    panic!("riscv64: fork is not implemented");
}

/// Enter the user mode from the saved user state `handle`: load its
/// registers, free the state, and return to the user program through them.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_enter_user_state(_handle: usize) {
    panic!("riscv64: fork is not implemented");
}

/// The user stack pointer in the trap frame `frame`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_sp(_frame: usize) -> usize {
    panic!("riscv64: notes are not implemented");
}

/// The user registers at the top of the kernel stack `stack`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_registers(
    _stack: usize,
    _registers: *mut port::arch::UserRegisters,
) {
    panic!("riscv64: user mode is not implemented");
}

/// Change the user registers at the top of the kernel stack `stack`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_set_user_registers(
    _stack: usize,
    _registers: *const port::arch::UserRegisters,
) {
    panic!("riscv64: user mode is not implemented");
}

/// Have the program with the kernel stack `stack` do one instruction.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_set_user_step(_stack: usize) {
    panic!("riscv64: user mode is not implemented");
}

/// Have the next return to user mode trap after one instruction.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_step_user() {
    panic!("riscv64: user mode is not implemented");
}

/// Where the program with the registers in `context` is.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_user_links(
    _context: *const port::arch::UserContext,
) -> port::arch::Links {
    panic!("riscv64: user mode is not implemented");
}

/// Keep the user context in `frame` and have the return enter a note handler.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_note_enter(
    _frame: usize,
    _kept: *mut port::arch::UserContext,
    _handler: usize,
    _sp: usize,
    _len: usize,
) {
    panic!("riscv64: notes are not implemented");
}

/// Put a kept user context back into `frame`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_note_leave(
    _frame: usize,
    _kept: *const port::arch::UserContext,
) -> u64 {
    panic!("riscv64: notes are not implemented");
}

/// Copy the running program's floating-point and vector registers to `state`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fp_save(_state: *mut port::arch::FpState) {
    panic!("riscv64: user mode is not implemented");
}

/// Load the running program's floating-point and vector registers from `state`.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_fp_load(_state: *const port::arch::FpState) {
    panic!("riscv64: user mode is not implemented");
}
