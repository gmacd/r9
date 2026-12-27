//! The Raspberry Pi's screen, which the firmware sets up and r9 asks it for.

use crate::{deviceutil, display, mailbox, pagealloc};
use port::Result;
use port::fdt::DeviceTree;
use port::mem::{PhysAddr, PhysRange, VirtRange};
use port::screen::{Geometry, Screen, Second};

#[cfg(not(test))]
use port::println;

/// A flip changes only the low 32 bits of the address in a display list.
const SECOND_BELOW: PhysAddr = PhysAddr::new(1 << 32);

const OPAQUE_BLACK: u32 = 0xff00_0000;

/// Find the screen, if the board has a mailbox to ask for one.  Without a screen
/// r9 carries on.  The interrupt controller must be set up.
pub fn init(dt: &DeviceTree) {
    if !mailbox::present() {
        return;
    }
    match find(dt) {
        Ok((mut screen, memory)) => {
            let Geometry { width, height, pitch } = screen.geometry;
            println!("screen: {width}x{height}, {pitch} bytes a row, at {memory}");
            screen.second = second(dt, &screen, memory.start);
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
    Ok((Screen { geometry, pixels, second: None }, memory))
}

/// Make the second buffer for `screen`, whose first is at `first`, and find out
/// whether the display can flip.
fn second(dt: &DeviceTree, screen: &Screen, first: PhysAddr) -> Option<Second> {
    let (pixels, second) = match allocate(screen.pixels.size()) {
        Ok(buffer) => buffer,
        Err(err) => {
            println!("screen: no second buffer: {err}");
            return None;
        }
    };
    let display = match display::init(dt, &screen.geometry, [first, second]) {
        Ok(display) => {
            println!("screen: flips to a second buffer at {:#x}", second.addr());
            Some(display)
        }
        Err(err) => {
            println!("screen: can't flip, so it copies: {err}");
            None
        }
    };
    Some(Second { pixels, display })
}

/// Allocate a black buffer of `len` bytes, and return where it is mapped and its
/// physical address.
fn allocate(len: usize) -> Result<(VirtRange, PhysAddr)> {
    let memory = pagealloc::allocate_physrange(len, SECOND_BELOW)
        .map_err(|_| "there is not enough memory in one piece")?;
    let pages = match deviceutil::map_uncached(memory) {
        Ok(pages) => pages,
        Err(err) => {
            for page in memory.step_by_rounded(port::mem::PAGE_SIZE_4K) {
                let _ = pagealloc::free_physpage(page);
            }
            return Err(err);
        }
    };
    deviceutil::clean_and_invalidate(pages);
    let pixels = core::ptr::with_exposed_provenance_mut::<u32>(pages.start);
    // SAFETY: the pages were just mapped here for writing, nothing else uses them,
    // and they hold whole words.
    unsafe { core::slice::from_raw_parts_mut(pixels, pages.size() / 4) }.fill(OPAQUE_BLACK);
    Ok((VirtRange::with_len(pages.start, len), memory.start))
}
