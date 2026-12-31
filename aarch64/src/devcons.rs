//! The console's UART.  Boot chooses it and sets it up on the only CPU that runs then.  After
//! that every CPU writes to it under the lock of [`port::devcons`], and one driver at a time
//! takes its input: the receive interrupt, or the process that polls.

use crate::console::{self, Kind};
use crate::pcie;
use crate::pre_mmu::{early_uart, early_uart_chosen, early_uart_va, putb};
use crate::rp1;
use crate::timer;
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

    /// The device tree node the UART was chosen from.
    fn node(&self) -> Node {
        match self {
            ConsoleUart::Mini(_, node) => *node,
            ConsoleUart::Pl011(_, node) => *node,
        }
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

/// How the kernel leaves the machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leave {
    Reset,
    Off,
}

/// Reset the machine, because the reset keys were typed.  `cargo xtask netboot
/// --reboot` looks for the message.
fn reset() {
    leave(Leave::Reset);
}

/// Reset the machine or switch it off.  Returns only if that can't be done, and says so.  The
/// kernel may hang, so nothing here takes a lock but the console's own.
pub fn leave(how: Leave) {
    let (doing, fails) = match how {
        Leave::Reset => ("resetting", "can't reset"),
        Leave::Off => ("switching off", "can't switch off"),
    };
    if !crate::psci::present() {
        println!("console: {fails}: no psci");
        return;
    }
    println!("console: {doing}");
    // This comes well before the call, so that one who feeds it just now is done by then.
    let was_fed = crate::watchdog::forbid_feeding();
    crate::usb::stop(crate::usb::End::Now);
    crate::hdmi::silence();
    if let Some(ConsoleUart::Pl011(uart, _)) = CONSOLE.get() {
        uart.flush(&timer::wait_for);
    }
    let left = match how {
        Leave::Reset => crate::psci::system_reset(),
        Leave::Off => crate::psci::system_off(),
    };
    if let Err(msg) = left {
        println!("console: {fails}: {msg}");
    }
    if was_fed {
        crate::watchdog::allow_feeding();
    }
}

/// Wait for the reset keys after a panic, with interrupts masked.  Nothing
/// else runs, so this reads the UART itself, and keeps the watchdog from
/// resetting the board before anybody has read the panic.  Without a console
/// that could show it, the watchdog isn't fed, and resets the board.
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

/// What the UART at `node` is behind: `rp1`, or `None` if it isn't behind PCI.
/// One that is faults the CPU unless RP1 is up, so then it is an error.
fn behind<T>(dt: &DeviceTree, node: &Node, rp1: Option<T>) -> Result<Option<T>> {
    if console::is_behind_pci(dt, node) {
        rp1.map(Some).ok_or("it is behind pcie, which isn't up")
    } else {
        Ok(None)
    }
}

/// Build the console UART that [`console::choose`] picked.  Nothing has set up
/// one in RP1 since the link's reset, so its clock comes first, before any
/// access to it.
fn build(dt: &DeviceTree, kind: Kind, node: Node, rp1: Option<&pcie::Rp1>) -> Result<ConsoleUart> {
    let rp1 = behind(dt, &node, rp1)?;
    match (kind, rp1) {
        (Kind::MiniUart, None) => MiniUart::new(dt, node).map(|uart| ConsoleUart::Mini(uart, node)),
        (Kind::MiniUart, Some(_)) => Err("rp1 has no mini uart"),
        (Kind::Pl011, None) => Pl011::new(dt, node).map(|uart| ConsoleUart::Pl011(uart, node)),
        (Kind::Pl011, Some(rp1)) => {
            let clock_hz = rp1::set_up_uart0(dt, node, rp1)?;
            let uart = Pl011::new(dt, node)?;
            uart.set_baud_rate(clock_hz, &timer::wait_for)?;
            Ok(ConsoleUart::Pl011(uart, node))
        }
    }
}

/// Set up the console, on a UART behind PCI only if there is an `rp1`.  The
/// watchdog may be fed from here on, unless the device tree names a console and
/// it can't be used.
pub fn init(dt: &DeviceTree, rp1: Option<&pcie::Rp1>) {
    let Some((kind, node)) = console::choose(dt) else {
        println!("can't find a console uart");
        crate::watchdog::allow_feeding();
        return;
    };
    let uart = match build(dt, kind, node, rp1) {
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
    crate::watchdog::allow_feeding();
}

/// Start the console's input, once the GIC is set up: from the console UART's
/// receive interrupt if it is a GIC interrupt, else by polling.  Without a UART
/// there's no input, and one behind RP1 waits for [`start_behind_rp1`].
pub fn start(dt: &DeviceTree) {
    let Some(uart) = CONSOLE.get() else {
        return;
    };
    if console::is_behind_pci(dt, &uart.node()) {
        return;
    }
    match crate::gic::intid_from_dt(dt, uart.node(), 0) {
        Ok(intid) => {
            crate::gic::enable(intid, rx_interrupt);
            uart.enable_receive_interrupt();
        }
        Err(msg) => poll(msg),
    }
}

/// Start the input of a console UART behind RP1, from its receive interrupt if
/// that passes a self-test, else by polling.  IRQ must be unmasked and the timer
/// running, and [`rp1::init`] comes first.
pub fn start_behind_rp1(dt: &DeviceTree) {
    let Some(uart) = CONSOLE.get() else {
        return;
    };
    if !console::is_behind_pci(dt, &uart.node()) {
        return;
    }
    match enable_rp1_interrupt(dt, uart) {
        Ok(()) => println!("rp1: interrupt self-test ok"),
        Err(msg) => poll(msg),
    }
}

/// Have the console UART's receive interrupt reach [`rx_interrupt`] through RP1.
/// After an error the UART's interrupts are still masked, and so is its source
/// in RP1.
fn enable_rp1_interrupt(dt: &DeviceTree, uart: &ConsoleUart) -> Result<()> {
    let source = rp1::source_from_dt(dt, uart.node())?;
    rp1::INTERRUPTS.attach(source, rx_interrupt)?;
    rp1::INTERRUPTS.unmask(source.number)?;
    rp1::INTERRUPTS.selftest(source, &timer::wait_for)?;
    uart.enable_receive_interrupt();
    Ok(())
}

/// Start the process that polls for input, because of `msg`.
fn poll(msg: &str) {
    println!("console: polling for input: {msg}");
    port::proc::kproc("conspoll", poll_input, 0);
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
        port::sleep::sleep_ms_uninterrupted(POLL_MS);
    }
}

/// The console UART's receive interrupt: every waiting byte goes to the
/// console's input.
fn rx_interrupt(_interrupt: usize) {
    if let Some(uart) = CONSOLE.get() {
        uart.drain_input();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn only_a_uart_behind_pci_needs_rp1() {
        let dt = DeviceTree::new(include_bytes!("../lib/bcm2712-rpi-500.dtb")).unwrap();
        let header = dt.alias_node("uart0").unwrap();
        let debug = dt.alias_node("serial10").unwrap();
        assert!(behind(&dt, &header, None::<()>).is_err());
        assert_eq!(behind(&dt, &header, Some(())), Ok(Some(())));
        assert_eq!(behind(&dt, &debug, None::<()>), Ok(None));
        assert_eq!(behind(&dt, &debug, Some(())), Ok(None));
    }
}
