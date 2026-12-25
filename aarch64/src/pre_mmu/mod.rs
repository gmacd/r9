// Code in this module should only be called before the MMU is enabled.

mod util;
mod vminit;

// The early console's register code is shared with the post-MMU console in
// `crate::devcons`, which writes through the fixed mapping `init_vm` makes.
pub(crate) use util::{early_uart, early_uart_chosen, early_uart_va, putb};
