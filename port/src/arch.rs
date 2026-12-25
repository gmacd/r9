//! The machine interface: the functions portable code needs from the
//! machine, starting with interrupt masking.
//!
//! Each kernel crate defines `arch_splhi`, `arch_splx`, `arch_islo` and
//! `arch_cpu_id` with `#[unsafe(no_mangle)]`, and this module's wrappers are
//! what kernel code uses.  In a test build the functions act on a
//! thread-local flag, since the real instructions cannot run there.
//!
//! `arch_cpu_id` returns the number of the CPU running the kernel; the
//! per-CPU state in [`crate::mach`] is found through it.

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
