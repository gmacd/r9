#![cfg(not(test))]

extern crate alloc;

use alloc::alloc::Layout;
use core::panic::PanicInfo;

#[cfg(not(test))]
use port::println;

// TODO
//  - Add qemu integration test
/// Print the panic, stop the devices that would go on using memory or making sound, and then do
/// nothing but wait for the console's reset keys.  Interrupts are masked first, so the tick cannot
/// preempt the panicking process and let the rest of the kernel run on.
#[panic_handler]
pub fn panic(info: &PanicInfo) -> ! {
    port::arch::splhi();
    println!("{}\n", info);
    crate::usb::stop(crate::usb::End::Now);
    crate::hdmi::silence();

    crate::devcons::wait_for_reset()
}

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    panic!("oom");
}
