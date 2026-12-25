// Racy to start.

use crate::uartmini::MiniUart;
use port::devcons::Console;
use port::fdt::DeviceTree;
use port::once::Once;
#[cfg(not(test))]
use port::println;
// The aarch64 devcons implementation is focussed on Raspberry Pi 4 for now.

// Useful links
// - Raspberry Pi Processors
//     https://www.raspberrypi.com/documentation/computers/processors.html
// - Raspberry Pi Hardware
//     https://www.raspberrypi.com/documentation/computers/raspberry-pi.html
// - Raspi4 BCM2711
//     Datasheet https://datasheets.raspberrypi.com/bcm2711/bcm2711-peripherals.pdf
// - Mailbox
//     https://github.com/raspberrypi/firmware/wiki/Mailbox-property-interface

// Raspberry Pi 4 has 4 UARTs:
// - UART0 PL011
// - UART1 miniUART
// - UART2 PL011
// - UART3 PL011

/// The console's UART, published by [`init`] and read by the receive
/// interrupt's handler.
static MINIUART: Once<MiniUart> = Once::new();

pub fn init(dt: &DeviceTree) {
    let uart = match MiniUart::new_with_map_ranges(dt) {
        Ok(uart) => uart,
        Err(msg) => {
            println!("can't initialise uart: {msg:?}");
            return;
        }
    };
    uart.init();

    if let Ok(uart) = MINIUART.set(uart) {
        Console::set_uart(uart);
    }
}

/// Take the mini UART's receive interrupt for the console's input, once the
/// GIC is set up.  Without a UART, or its interrupt, there's no input.
pub fn start(dt: &DeviceTree) {
    let Some(uart) = MINIUART.get() else {
        return;
    };
    let Ok(intid) = MiniUart::find_intid(dt) else {
        return;
    };
    crate::gic::enable(intid, rx_interrupt);
    uart.enable_receive_interrupt();
}

/// The mini UART's receive interrupt: every waiting byte goes to the
/// console's input.
fn rx_interrupt() {
    if let Some(uart) = MINIUART.get() {
        uart.drain_input();
    }
}
