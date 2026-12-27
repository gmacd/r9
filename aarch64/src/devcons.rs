// Racy to start.

use crate::console::{self, Kind};
use crate::pre_mmu::{early_uart, early_uart_chosen, early_uart_va, putb};
use crate::uartmini::MiniUart;
use crate::uartpl011::Pl011;
use port::Result;
use port::devcons::Console;
use port::devcons::Uart;
use port::fdt::{DeviceTree, Node};
use port::once::Once;
#[cfg(not(test))]
use port::println;

/// The early console, registered with `port::devcons` at the start of
/// `main9`, so every `println!` and panic is visible until [`init`]
/// replaces it with the real driver.  It writes through the fixed mapping
/// `init_vm` made of the early UART's registers.
pub struct EarlyConsole;

impl Uart for EarlyConsole {
    fn putb(&self, b: u8) {
        let (kind, base) = early_uart();
        putb(kind, early_uart_va(base), b);
    }

    fn getb(&self) -> Option<u8> {
        None
    }
}

/// Register the early console with `port::devcons`, so everything printed
/// before the real driver is up is visible.  Does nothing when no early
/// UART was chosen.
pub fn register_early_console() {
    if early_uart_chosen() {
        Console::set_uart(&EarlyConsole);
    }
}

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
/// interrupt's handler.  The device tree node it was chosen from is kept, so
/// [`start`] can find its interrupt.
static CONSOLE: Once<ConsoleUart> = Once::new();

/// The two UARTs the console runs on: the Pi's mini UART, or the Arm PL011
/// that QEMU's `virt` machine provides.  Both drivers present the same
/// [`init`], [`Uart`], receive-interrupt and input-draining operations, so
/// the console code below is written once over this enum.
enum ConsoleUart {
    Mini(MiniUart, Node),
    Pl011(Pl011, Node),
}

impl ConsoleUart {
    fn init(&self) {
        match self {
            ConsoleUart::Mini(uart, _) => uart.init(),
            ConsoleUart::Pl011(uart, _) => uart.init(),
        }
    }

    /// The selected UART's interrupt: entry 0 of the node it was chosen
    /// from.
    fn find_intid(&self, dt: &DeviceTree) -> Result<usize> {
        let node = match self {
            ConsoleUart::Mini(_, node) => *node,
            ConsoleUart::Pl011(_, node) => *node,
        };
        crate::gic::intid_from_dt(dt, node, 0)
    }

    fn enable_receive_interrupt(&self) {
        match self {
            ConsoleUart::Mini(uart, _) => uart.enable_receive_interrupt(),
            ConsoleUart::Pl011(uart, _) => uart.enable_receive_interrupt(),
        }
    }

    fn drain_input(&self) {
        match self {
            ConsoleUart::Mini(uart, _) => uart.drain_input(),
            ConsoleUart::Pl011(uart, _) => uart.drain_input(),
        }
    }
}

/// Reset the machine, because the reset keys were typed.  `cargo xtask netboot
/// --reboot` looks for the first message.
fn reset() {
    if !crate::psci::present() {
        println!("console: can't reset: no psci");
        return;
    }
    println!("console: resetting");
    if let Some(ConsoleUart::Pl011(uart, _)) = CONSOLE.get() {
        uart.flush();
    }
    if let Err(msg) = crate::psci::system_reset() {
        println!("console: can't reset: {msg}");
    }
}

/// Wait for the reset keys after a panic, with interrupts masked.  Nothing
/// else runs, so this reads the UART itself, and keeps the watchdog from
/// resetting the board before anybody has read the panic.
#[cfg(not(test))]
pub fn wait_for_reset() -> ! {
    loop {
        crate::watchdog::feed();
        if let Some(b) = CONSOLE.get().and_then(|uart| uart.getb()) {
            port::devcons::watch_for_reset(b);
        }
        core::hint::spin_loop();
    }
}

impl Uart for ConsoleUart {
    fn putb(&self, b: u8) {
        match self {
            ConsoleUart::Mini(uart, _) => uart.putb(b),
            ConsoleUart::Pl011(uart, _) => uart.putb(b),
        }
    }

    fn getb(&self) -> Option<u8> {
        match self {
            ConsoleUart::Mini(uart, _) => uart.getb(),
            ConsoleUart::Pl011(uart, _) => uart.getb(),
        }
    }
}

/// Build the console [`console::choose`] picked, from the node it chose.
fn select(dt: &DeviceTree) -> Result<ConsoleUart> {
    let (kind, node) = console::choose(dt).ok_or("can't find a console uart")?;
    match kind {
        Kind::MiniUart => MiniUart::new(dt, node).map(|uart| ConsoleUart::Mini(uart, node)),
        Kind::Pl011 => Pl011::new(dt, node).map(|uart| ConsoleUart::Pl011(uart, node)),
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
    port::devcons::set_reset(reset);
}

/// Start the console's input, once the GIC is set up: from the console UART's
/// receive interrupt if it is a GIC interrupt, else by polling.  Without a UART
/// there's no input.
pub fn start(dt: &DeviceTree) {
    let Some(uart) = CONSOLE.get() else {
        return;
    };
    match uart.find_intid(dt) {
        Ok(intid) => {
            crate::gic::enable(intid, rx_interrupt);
            uart.enable_receive_interrupt();
        }
        Err(msg) => {
            println!("console: polling for input: {msg}");
            port::proc::kproc("conspoll", poll_input, 0);
        }
    }
}

/// How long the polling process asks to sleep.  It is shorter than a tick, and
/// a timed sleep ends on a tick, so the process runs once a tick.
const POLL_MS: u64 = 1;

/// The kernel process that polls a console UART whose interrupt can't be
/// taken.  At 115200 baud a tick is longer than a PL011's receive FIFO takes to
/// fill, so typing is safe but pasted text can lose bytes.
fn poll_input(_arg: usize) {
    let Some(uart) = CONSOLE.get() else {
        return;
    };
    loop {
        uart.drain_input();
        port::sleep::sleep_ms(POLL_MS);
    }
}

/// The console UART's receive interrupt: every waiting byte goes to the
/// console's input.
fn rx_interrupt() {
    if let Some(uart) = CONSOLE.get() {
        uart.drain_input();
    }
}
