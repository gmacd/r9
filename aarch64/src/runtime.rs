#![cfg(not(test))]

extern crate alloc;

use alloc::alloc::Layout;
use core::panic::PanicInfo;

#[cfg(not(test))]
use port::println;

// TODO
//  - Add qemu integration test
/// Print the panic and stop, but for the console's reset keys.  Interrupts are masked first, so the tick cannot
/// preempt the panicking process and let the rest of the kernel run on.  Sound would go on, so it is stopped too.
#[panic_handler]
pub fn panic(info: &PanicInfo) -> ! {
    port::arch::splhi();
    println!("{}\n", info);
    crate::hdmi::silence();

    crate::devcons::wait_for_reset()
}

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    panic!("oom");
}
