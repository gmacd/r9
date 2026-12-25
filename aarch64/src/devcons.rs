// Racy to start.

use crate::uartmini::MiniUart;
use crate::uartpl011::Pl011;
use port::Result;
use port::devcons::Console;
use port::devcons::Uart;
use port::fdt::DeviceTree;
use port::once::Once;
#[cfg(not(test))]
use port::println;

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
static CONSOLE: Once<ConsoleUart> = Once::new();

/// The two UARTs the console runs on: the Pi's mini UART, or the Arm PL011
/// that QEMU's `virt` machine provides.  Both drivers present the same
/// [`init`], [`Uart`], receive-interrupt and input-draining operations, so
/// the console code below is written once over this enum.
enum ConsoleUart {
    Mini(MiniUart),
    Pl011(Pl011),
}

impl ConsoleUart {
    fn init(&self) {
        match self {
            ConsoleUart::Mini(uart) => uart.init(),
            ConsoleUart::Pl011(uart) => uart.init(),
        }
    }

    /// The selected UART's interrupt, from its device tree node.
    fn find_intid(&self, dt: &DeviceTree) -> Result<usize> {
        match self {
            ConsoleUart::Mini(_) => MiniUart::find_intid(dt),
            ConsoleUart::Pl011(_) => Pl011::find_intid(dt),
        }
    }

    fn enable_receive_interrupt(&self) {
        match self {
            ConsoleUart::Mini(uart) => uart.enable_receive_interrupt(),
            ConsoleUart::Pl011(uart) => uart.enable_receive_interrupt(),
        }
    }

    fn drain_input(&self) {
        match self {
            ConsoleUart::Mini(uart) => uart.drain_input(),
            ConsoleUart::Pl011(uart) => uart.drain_input(),
        }
    }
}

impl Uart for ConsoleUart {
    fn putb(&self, b: u8) {
        match self {
            ConsoleUart::Mini(uart) => uart.putb(b),
            ConsoleUart::Pl011(uart) => uart.putb(b),
        }
    }

    fn getb(&self) -> Option<u8> {
        match self {
            ConsoleUart::Mini(uart) => uart.getb(),
            ConsoleUart::Pl011(uart) => uart.getb(),
        }
    }
}

/// Pick the console the way the early console does: the mini UART if the tree
/// has one, else the first PL011.
fn select(dt: &DeviceTree) -> Result<ConsoleUart> {
    if dt.find_compatible_reg("brcm,bcm2835-aux-uart", 0).is_some() {
        MiniUart::new_with_map_ranges(dt).map(ConsoleUart::Mini)
    } else {
        Pl011::new(dt).map(ConsoleUart::Pl011)
    }
}

pub fn init(dt: &DeviceTree) {
    let uart = match select(dt) {
        Ok(uart) => uart,
        Err(msg) => {
            println!("can't initialise uart: {msg:?}");
            return;
        }
    };
    uart.init();

    if let Ok(uart) = CONSOLE.set(uart) {
        Console::set_uart(uart);
    }
}

/// Take the console UART's receive interrupt for the console's input, once the
/// GIC is set up.  Without a UART, or its interrupt, there's no input.
pub fn start(dt: &DeviceTree) {
    let Some(uart) = CONSOLE.get() else {
        return;
    };
    let Ok(intid) = uart.find_intid(dt) else {
        return;
    };
    crate::gic::enable(intid, rx_interrupt);
    uart.enable_receive_interrupt();
}

/// The console UART's receive interrupt: every waiting byte goes to the
/// console's input.
fn rx_interrupt() {
    if let Some(uart) = CONSOLE.get() {
        uart.drain_input();
    }
}
