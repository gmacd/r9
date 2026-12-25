use crate::uart16550::Uart16550;
use port::devcons::Console;
use port::fdt::DeviceTree;
use port::once::Once;

static UART: Once<Uart16550> = Once::new();

pub fn init(dt: &DeviceTree) {
    let ns16550a_reg = dt
        .find_compatible("ns16550a")
        .next()
        .and_then(|uart| dt.property_translated_reg_iter(uart).next())
        .and_then(|reg| reg.regblock())
        .unwrap();

    let mut uart = Uart16550::new(ns16550a_reg);
    uart.init(115_200);

    if let Ok(uart) = UART.set(uart) {
        Console::set_uart(uart);
    }
}
