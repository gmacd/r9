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
}
