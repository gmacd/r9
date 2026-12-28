//! Plan 9's `sleep`: `sleep time` does nothing for `time` seconds, which may have a
//! fraction and be up to 9223372036.854.  The kernel counts milliseconds, so what is left
//! under one counts as a whole one.  An `interrupt` ends it with the status `interrupted`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::time;

/// The status of a sleep that a note ended.
const INTERRUPTED: &str = "interrupted";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let is_right = flags.next_flag().is_none();
    let mut operands = flags.operands();
    let time = operands.next().and_then(time::nanoseconds);
    let (true, Some(time), None) = (is_right, time, operands.next()) else {
        libr9::usage("sleep time")
    };
    let _ = libr9::on_note(end);
    if !libr9::sleep(time.div_ceil(1_000_000)) {
        libr9::exits(libr9::last_error().as_str())
    }
}

/// The note handler.  It ends the program itself, so an `interrupt` that comes before the
/// sleep has begun is not lost.
fn end(note: &str) -> bool {
    if note == "interrupt" {
        libr9::exits(INTERRUPTED)
    }
    false
}
