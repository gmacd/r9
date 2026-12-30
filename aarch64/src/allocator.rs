#[cfg(not(test))]
mod global {
    use port::allocator::global::{GlobalHeap, GlobalQuickAlloc};

    #[global_allocator]
    static GLOBAL_ALLOCATOR: GlobalQuickAlloc = unsafe {
        GlobalQuickAlloc::new({
            static mut HEAP: GlobalHeap = GlobalHeap::new();
            &raw mut HEAP
        })
    };

    /// The bytes of the kernel heap in use.
    pub fn used_bytes() -> usize {
        GLOBAL_ALLOCATOR.used_bytes()
    }
}

#[cfg(not(test))]
pub use global::used_bytes;

/// The host tests run on the host's own allocator, which has no count.
#[cfg(test)]
pub fn used_bytes() -> usize {
    0
}

/// The size of the heap in bytes.
pub const SIZE: usize = size_of::<port::allocator::global::GlobalHeap>();
