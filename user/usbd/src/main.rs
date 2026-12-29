//! Drives the USB keyboards and mice: `usbd [-v]`.
//!
//! What they do goes to the input device, `#i`, as if typed and moved there.  They can come
//! and go at any time.  The program returns at once and leaves a process for each controller,
//! which gives the devices at its ports their addresses, one for each hub that is plugged in,
//! which does the same, and some for each keyboard or mouse, so that one that breaks stops no
//! other.  Without a controller it does nothing.
//!
//! A device that doesn't come up, doesn't answer any more, or of which nothing works after some
//! tries, is reset and added anew for as long as it is plugged in.  After 5 failures in a row that
//! is reported, and then done every 10 to 30 seconds.  A new plug starts afresh, and so does a
//! failure after a minute's work.  If only some of its interfaces work, those go on, and the
//! others are left out until the device is reset or plugged anew.  A device whose descriptors still
//! make no sense after 5 resets is left alone.
//!
//! The keys are those of a UK keyboard.  One that is held types its character again and again.
//! A device that is no keyboard, mouse or hub gets a line on descriptor 2 and is left alone.
//! Up to 5 hubs can be behind one another.  Tablets, which say where they are and not how far they
//! moved, do nothing.
//!
//! With `-v` it prints the descriptors of each device that comes, in hexadecimal.
//!
//! The processes are in a note group of their own, or a ^C that is typed would end them, and
//! they have a name space without mounts.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String};

use core::sync::atomic::{AtomicBool, Ordering};

mod device;
mod hub;
mod input;

/// The directory of the USB device.
const USB: &str = "#u/usb";

/// A device that is gone, which is no fault.
const DETACHED: &str = "usb device is detached";

/// The error of a request that a device didn't answer.
const NO_ANSWER: &str = "crc/timeout";

const USAGE: &str = "usbd [-v]";

/// Whether to print the devices' descriptors.
static IS_VERBOSE: AtomicBool = AtomicBool::new(false);

/// Print a descriptor of the device called `name`, if that is asked for.
fn print_descriptor(name: &str, what: &str, bytes: &[u8]) {
    if !IS_VERBOSE.load(Ordering::Relaxed) {
        return;
    }
    for (i, line) in bytes.chunks(32).enumerate() {
        let hex: String = line.iter().map(|byte| format!(" {byte:02x}")).collect();
        libr9::eprintln!("usbd: {name}: {what} {:3}:{hex}", i * 32);
    }
}

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// Give up the descriptors of who started this, which may wait for the end of a pipe.  What is
/// printed goes to the console.
fn keep_nothing() -> Result<(), libr9::Error> {
    for fd in 0..NFD {
        let _ = libr9::File::from_fd(fd).close();
    }
    for (fd, path, mode) in
        [(0, "#c/null", libr9::OREAD), (1, "#c/null", libr9::OWRITE), (2, "#c/cons", libr9::OWRITE)]
    {
        let file = libr9::File::open(path, mode)?;
        if file.fd() == fd {
            file.into_fd();
        } else {
            file.dup_to(fd)?;
        }
    }
    Ok(())
}

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'v' => IS_VERBOSE.store(true, Ordering::Relaxed),
            _ => libr9::usage(USAGE),
        }
    }
    if flags.operands().next().is_some() {
        libr9::usage(USAGE);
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
                keep_nothing().unwrap_or_else(|err| libr9::fail("console", err));
                if !libr9::on_note(input::on_alarm) || !libr9::on_note(hub::on_reminder) {
                    libr9::exits("no handler");
                }
                hub::drive_root(&name).unwrap_or_else(|err| libr9::fail(&name, err));
                libr9::exits("");
            }
            Ok(libr9::Forked::Parent(_)) => {}
            Err(err) => libr9::fail("fork", err),
        }
    }
}
