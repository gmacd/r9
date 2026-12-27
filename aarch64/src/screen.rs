//! The Raspberry Pi's screen, which the firmware sets up and r9 asks it for.

use crate::{deviceutil, mailbox, pagealloc};
use port::Result;
use port::fdt::DeviceTree;
use port::mem::{PhysRange, VirtRange};
use port::screen::Screen;

#[cfg(not(test))]
use port::println;

/// Find the screen, if the board has a mailbox to ask for one.  Without a screen
/// r9 carries on.
pub fn init(dt: &DeviceTree) {
    if !mailbox::present() {
        return;
    }
    match find(dt) {
        Ok((screen, memory)) => {
            let port::screen::Geometry { width, height, pitch } = screen.geometry;
            println!("screen: {width}x{height}, {pitch} bytes a row, at {memory}");
            port::screen::register(screen);
        }
        Err(err) => println!("screen: none: {err}"),
    }
}

fn find(dt: &DeviceTree) -> Result<(Screen, PhysRange)> {
    let mailbox::Framebuffer { geometry, memory } =
        mailbox::get_framebuffer().map_err(|_| "the firmware gave no framebuffer")?;
    geometry.check(&memory)?;
    if pagealloc::is_memory(dt, &memory) {
        return Err("the framebuffer is in memory that r9 uses");
    }
    let pages = deviceutil::map_uncached(memory)?;
    let pixels = VirtRange::with_len(pages.start, geometry.pitch * geometry.height);
    Ok((Screen { geometry, pixels }, memory))
}
