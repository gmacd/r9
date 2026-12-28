//! QEMU's `ramfb`, a display that shows pixels in memory r9 chooses.  It is set up with
//! one message through the firmware configuration device, `fw_cfg`, which QEMU
//! describes in `docs/specs/fw_cfg.rst`.  It has no frame signal.

use crate::deviceutil::{self, map_device_register};
use crate::io::Mmio;
use crate::vm::PageSize;
use port::Result;
use port::fdt::DeviceTree;
use port::mem::PhysAddr;
use port::screen::Geometry;

/// The device's register for the address of a request, high half first.  Writing the
/// low half starts the request.
const DMA_HIGH: usize = 16;
const DMA_LOW: usize = 20;

/// What the DMA register reads as when the device takes requests: `QEMU CFG`.
const SIGNATURE: [u32; 2] = [0x5145_4d55, 0x2043_4647];

/// The bits of a request's control word.  The item is in bits 31:16.
const ERROR: u32 = 1 << 0;
const READ: u32 = 1 << 1;
const SELECT: u32 = 1 << 3;
const WRITE: u32 = 1 << 4;

/// The item that lists the others: their number, and an entry for each.
const DIRECTORY: u32 = 0x19;

/// An entry: a size, the item in the high half of a word, and a name with zeros after it.
type Entry = [u32; 16];

const NAME: &[u8] = b"etc/ramfb";

/// Where the data of a request is in the page.  The request itself is at the start.
const DATA: usize = 64;

/// The format of the pixels, `XR24`: words with blue in the low bits.
const XRGB8888: u32 = 0x3432_5258;

/// The size of the screen, which is r9's to choose.
pub const GEOMETRY: Geometry = Geometry { width: 1024, height: 768, pitch: 4096 };

/// A `ramfb` that has nothing to show yet.
pub struct Ramfb {
    config: Config,
    item: u32,
}

/// The configuration device, and a page for its requests.
struct Config {
    regs: Mmio,
    page: Mmio,
    page_pa: PhysAddr,
}

impl Config {
    fn new(dt: &DeviceTree) -> Result<Option<Self>> {
        let Some(range) = dt.find_compatible_reg("qemu,fw-cfg-mmio", 0) else {
            return Ok(None);
        };
        let regs = map_device_register(range, PageSize::Page4K)?;
        if [DMA_HIGH, DMA_LOW].map(|offset| u32::from_be(regs.read32(offset))) != SIGNATURE {
            return Ok(None);
        }
        let (page, memory) = deviceutil::alloc_device_page(PageSize::Page4K)?;
        // SAFETY: the page was just mapped as device memory, for this alone.
        let page = unsafe { Mmio::new(page) };
        Ok(Some(Self { regs, page, page_pa: memory.start }))
    }

    /// Have the device move `len` bytes between the item and the page's data.
    fn request(&self, control: u32, len: usize) -> Result<()> {
        let page = self.page_pa.addr();
        let data = page + DATA as u64;
        let words = [control, len as u32, (data >> 32) as u32, data as u32];
        for (i, word) in words.into_iter().enumerate() {
            self.page.write32(4 * i, word.to_be());
        }
        deviceutil::complete_accesses();
        self.regs.write32(DMA_HIGH, ((page >> 32) as u32).to_be());
        self.regs.write32(DMA_LOW, (page as u32).to_be());
        deviceutil::complete_accesses();
        loop {
            match u32::from_be(self.page.read32(0)) {
                0 => return Ok(()),
                control if control & ERROR != 0 => return Err("fw_cfg refused a request"),
                _ => core::hint::spin_loop(),
            }
        }
    }

    /// Read the next words of an item, or its first when `select` chooses one.
    fn read<const N: usize>(&self, select: u32) -> Result<[u32; N]> {
        self.request(select | READ, 4 * N)?;
        Ok(core::array::from_fn(|i| u32::from_be(self.page.read32(DATA + 4 * i))))
    }
}

/// Choose the item `item` from its start on.
fn select(item: u32) -> u32 {
    item << 16 | SELECT
}

/// The item that `entry` is for, if its name is [`NAME`].
fn item_of(entry: &Entry) -> Option<u32> {
    let mut name = entry[2..].iter().flat_map(|word| word.to_be_bytes()).take_while(|b| *b != 0);
    name.by_ref().eq(NAME.iter().copied()).then_some(entry[1] >> 16)
}

/// The message that shows the pixels at `pixels`.
fn message(pixels: PhysAddr) -> [u32; 7] {
    let Geometry { width, height, pitch } = GEOMETRY;
    let addr = pixels.addr();
    let flags = 0;
    let sizes = [width, height, pitch].map(|size| size as u32);
    [(addr >> 32) as u32, addr as u32, XRGB8888, flags, sizes[0], sizes[1], sizes[2]]
}

/// The machine's `ramfb`, or `None` when it has none.
pub fn find(dt: &DeviceTree) -> Result<Option<Ramfb>> {
    let Some(config) = Config::new(dt)? else {
        return Ok(None);
    };
    let [count] = config.read(select(DIRECTORY))?;
    for _ in 0..count {
        if let Some(item) = item_of(&config.read(0)?) {
            return Ok(Some(Ramfb { config, item }));
        }
    }
    Ok(None)
}

impl Ramfb {
    /// Show the pixels at `pixels`, which are as [`GEOMETRY`] says.
    pub fn show(&self, pixels: PhysAddr) -> Result<()> {
        let message = message(pixels);
        for (i, word) in message.into_iter().enumerate() {
            self.config.page.write32(DATA + 4 * i, word.to_be());
        }
        self.config.request(select(self.item) | WRITE, size_of_val(&message))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(name: &[u8]) -> Entry {
        let mut bytes = [0; 64];
        bytes[..8].copy_from_slice(&[0, 0, 0, 28, 0, 0x2a, 0, 0]);
        bytes[8..8 + name.len()].copy_from_slice(name);
        core::array::from_fn(|i| u32::from_be_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()))
    }

    #[test]
    fn an_entry_is_found_by_its_whole_name() {
        assert_eq!(item_of(&entry(b"etc/ramfb")), Some(0x2a));
        for name in [&b""[..], b"etc/ramf", b"etc/ramfb2", &[b'e'; 56]] {
            assert_eq!(item_of(&entry(name)), None);
        }
    }

    #[test]
    fn the_message_describes_the_pixels() {
        let message = message(PhysAddr::new(0x1_4030_0000));
        assert_eq!(message, [1, 0x4030_0000, 0x3432_5258, 0, 1024, 768, 4096]);
        let len = GEOMETRY.pitch * GEOMETRY.height;
        assert_eq!(GEOMETRY.check(&port::mem::PhysRange::with_len(0, len)), Ok(()));
    }
}
