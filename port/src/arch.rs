//! The machine's interrupt interface.
//!
//! Each kernel crate defines `arch_splhi`, `arch_splx` and `arch_islo` with
//! `#[unsafe(no_mangle)]`, and this module's wrappers are what kernel code
//! uses.  In a test build the functions act on a thread-local flag, since
//! the real instructions cannot run there.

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
}

#[cfg(test)]
use core::cell::Cell;

#[cfg(test)]
std::thread_local! {
    static TEST_MASKED: Cell<bool> = const { Cell::new(false) };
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
