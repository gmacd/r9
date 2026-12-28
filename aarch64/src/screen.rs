//! The machine's screen: the Raspberry Pi's, which the firmware sets up and r9 asks it
//! for, or QEMU's `ramfb`.

use crate::{deviceutil, display, mailbox, pagealloc, ramfb};
use port::Result;
use port::fdt::DeviceTree;
use port::mem::{PhysAddr, PhysRange, VirtRange};
use port::screen::{Geometry, Screen, Second};

#[cfg(not(test))]
use port::println;

/// A flip changes only the low 32 bits of the address in a display list.
const SECOND_BELOW: PhysAddr = PhysAddr::new(1 << 32);

const OPAQUE_BLACK: u32 = 0xff00_0000;

/// Find the screen, if the machine has something to ask for one.  Without a screen r9
/// carries on.  The interrupt controller must be set up.
pub fn init(dt: &DeviceTree) {
    let found = if mailbox::present() { from_firmware(dt).map(Some) } else { from_ramfb(dt) };
    match found {
        Ok(None) => {}
        Ok(Some(mut screen)) => {
            let memory = screen.memory;
            let Geometry { width, height, pitch } = screen.geometry;
            println!("screen: {width}x{height}, {pitch} bytes a row, at {memory}");
            screen.second = second(dt, &screen);
            port::screen::register(screen);
        }
        Err(err) => println!("screen: none: {err}"),
    }
}

fn from_firmware(dt: &DeviceTree) -> Result<Screen> {
    let mailbox::Framebuffer { geometry, memory } =
        mailbox::get_framebuffer().map_err(|_| "the firmware gave no framebuffer")?;
    geometry.check(&memory)?;
    if pagealloc::is_memory(dt, &memory.round(port::mem::PAGE_SIZE_4K)) {
        return Err("the framebuffer is in memory that r9 uses");
    }
    let pages = deviceutil::map_uncached(memory)?;
    let len = geometry.pitch * geometry.height;
    let pixels = VirtRange::with_len(pages.start, len);
    Ok(Screen { geometry, pixels, memory, second: None })
}

fn from_ramfb(dt: &DeviceTree) -> Result<Option<Screen>> {
    let Some(ramfb) = ramfb::find(dt)? else {
        return Ok(None);
    };
    let geometry = ramfb::GEOMETRY;
    let (pixels, memory) = allocate(geometry.pitch * geometry.height)?;
    ramfb.show(memory.start)?;
    Ok(Some(Screen { geometry, pixels, memory, second: None }))
}

/// Make the second buffer for `screen`, and find out whether the display can flip.
fn second(dt: &DeviceTree, screen: &Screen) -> Option<Second> {
    let (pixels, memory) = match allocate(screen.pixels.size()) {
        Ok(buffer) => buffer,
        Err(err) => {
            println!("screen: no second buffer: {err}");
            return None;
        }
    };
    let buffers = [screen.memory.start, memory.start];
    let display = match display::init(dt, &screen.geometry, buffers) {
        Ok(display) => {
            println!("screen: flips to a second buffer at {:#x}", memory.start.addr());
            Some(display)
        }
        Err(err) => {
            println!("screen: can't flip, so it copies: {err}");
            None
        }
    };
    Some(Second { pixels, memory, display })
}

/// Allocate a black buffer of `len` bytes, and return where it is mapped and its pages.
fn allocate(len: usize) -> Result<(VirtRange, PhysRange)> {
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
    Ok((VirtRange::with_len(pages.start, len), memory))
}
