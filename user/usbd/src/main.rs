//! Drives the USB keyboards and mice: `usbd`.
//!
//! What they do goes to the input device, `#i`, as if typed and moved there.  They can come
//! and go at any time.  The program returns at once and leaves a process for each controller,
//! which gives the devices at its ports their addresses, and one for each keyboard or mouse,
//! so that one that breaks stops no other.  Without a controller it does nothing.
//!
//! The keys are those of a UK keyboard.  One that is held types its character again and again.
//! A device that is no keyboard or mouse gets a line on descriptor 2 and is left alone, and so
//! is a hub.  Tablets, which say where they are and not how far they moved, do nothing.
//!
//! The processes are in a note group of their own, or a ^C that is typed would end them, and
//! they have a name space without mounts.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod device;
mod hub;
mod input;

/// The directory of the USB device.
const USB: &str = "#u/usb";

/// A device that is gone, which is no fault.
const DETACHED: &str = "usb device is detached";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    if libr9::flags().operands().next().is_some() {
        libr9::usage("usbd");
    }
    // A kernel for a machine without USB may lack the device.
    let Ok(hubs) = hub::all() else { return };
    let server = libr9::RFPROC
        | libr9::RFFDG
        | libr9::RFCNAMEG
        | libr9::RFCENVG
        | libr9::RFNOTEG
        | libr9::RFNOWAIT;
    for name in hubs {
        match libr9::fork(server) {
            Ok(libr9::Forked::Child) => {
                hub::watch(&name).unwrap_or_else(|err| libr9::fail(&name, err));
                libr9::exits("");
            }
            Ok(libr9::Forked::Parent(_)) => {}
            Err(err) => libr9::fail("fork", err),
        }
    }
}
