use port::devcons::{Console, Uart};

struct Uart16550 {
    port: u16,
}

impl Uart for Uart16550 {
    fn putb(&self, b: u8) {
        crate::uart16550::putb(self.port, b);
    }

    fn getb(&self) -> Option<u8> {
        None
    }
}

static UART: Uart16550 = Uart16550 { port: 0x3f8 };

pub fn init() {
    Console::set_uart(&UART);
}
