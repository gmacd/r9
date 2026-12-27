#![cfg(not(test))]

extern crate alloc;

use alloc::alloc::Layout;
use core::panic::PanicInfo;

#[cfg(not(test))]
use port::println;

// TODO
//  - Add qemu integration test
/// Print the panic and stop.  Interrupts are masked first, so the tick cannot
/// preempt the panicking process and let the rest of the kernel run on.
#[panic_handler]
pub fn panic(info: &PanicInfo) -> ! {
    port::arch::splhi();
    println!("{}\n", info);

    #[allow(clippy::empty_loop)]
    loop {}
}

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    panic!("oom");
}
