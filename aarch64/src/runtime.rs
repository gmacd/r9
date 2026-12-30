#![cfg(not(test))]

extern crate alloc;

use alloc::alloc::Layout;
use core::panic::PanicInfo;

// TODO
//  - Add qemu integration test
/// Print the panic and stop, as [`die`](crate::fatal::die) says.
#[panic_handler]
pub fn panic(info: &PanicInfo) -> ! {
    crate::fatal::die(format_args!("{info}\n"), None)
}

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    panic!("oom");
}
