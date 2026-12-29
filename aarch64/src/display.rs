//! The BCM2712's display, which shows one of two buffers and changes between them
//! without tearing.
//!
//! The firmware sets the display up, and r9 keeps to what it chose.  The scaler
//! takes what it shows from a display list.  [`init`] copies the firmware's list
//! twice, with the address of a buffer in each, and a flip gives the scaler the
//! other list, which it takes when it starts its next frame.  The pixel valve then
//! interrupts, and the scaler says which list it has taken.
//!
//! The registers and lists are described in `spike/hardware/bcm2712-display.md`,
//! for D0 silicon only.

use core::sync::atomic::{AtomicU32, Ordering};

use port::Result;
use port::fdt::DeviceTree;
use port::mem::{PhysAddr, PhysRange};
use port::once::Once;
use port::screen::{Flip, Geometry};
use port::sleep::Rendez;

use crate::deviceutil::{Registers, complete_accesses, map_device_register};
use crate::io::Mmio;
use crate::{gic, vm};

const SCALER: &str = "brcm,bcm2712-hvs";

/// The pixel valve of each channel of the scaler that can show the screen.
const PIXEL_VALVES: [&str; 2] = ["brcm,bcm2712-pixelvalve0", "brcm,bcm2712-pixelvalve1"];

/// What the scaler's register 0 reads as on the silicon that this is written for.
const SCALER_ID: u32 = 0x2454;

const CHANNELS: usize = 0x100;
const CHANNEL_LEN: usize = 0x40;

/// Registers of a channel.
const NEXT_LIST: usize = 0x10;
const CHANNEL_STATUS: usize = 0x18;
const CURRENT_LIST: usize = 0x1c;

/// The bits of [`NEXT_LIST`] and [`CURRENT_LIST`] that hold a word index.
const LIST_INDEX: u32 = 0xfff;

const STATUS_MODE: u32 = 0b11 << 13;
const STATUS_MODE_RUNNING: u32 = 0b10 << 13;

/// Where the display lists start.
const LISTS: usize = 0x4000;

/// The word each of r9's lists starts at.  The firmware's are all before them.
const OUR_LISTS: [usize; 2] = [2048, 3072];

/// The most words of a list: the room for each of r9's.
const LIST_MAX: usize = OUR_LISTS[1] - OUR_LISTS[0];

/// The first word of an entry in a list.
const ENTRY_END: u32 = 1 << 31;
const ENTRY_PLANE: u32 = 1 << 30;
const ENTRY_LEN_SHIFT: u32 = 24;
const ENTRY_LEN: u32 = 0x3f;

/// The words of a plane.
const PLANE_SIZE: usize = 3;
const PLANE_ADDRESS_HIGH: usize = 5;
const PLANE_ADDRESS: usize = 6;
const PLANE_LEN: usize = 8;

/// Bits of [`PLANE_ADDRESS_HIGH`] that belong to the address.
const ADDRESS_HIGH: u32 = 0xff;

/// Registers of a pixel valve, which have a bit for each interrupt.
const INTERRUPT_ENABLE: usize = 0x24;
const INTERRUPT_STATUS: usize = 0x28;

/// The last visible row has been sent.
const FRONT_PORCH: u32 = 1 << 7;

/// How long a flip may take.  A frame is about 17 ms.
const LIMIT_MS: u64 = 100;

/// Waits until a condition is true, for [`LIMIT_MS`] at most, and returns whether
/// it became so.
type Wait<'a> = dyn Fn(&dyn Fn() -> bool) -> bool + 'a;

static DISPLAY: Once<Display<Mmio>> = Once::new();

/// Where the process that flips waits for the interrupt.
static FLIPPED: Rendez = Rendez::new();

/// The channel of the scaler that shows the screen, and its pixel valve.
struct Display<R> {
    scaler: R,
    valve: R,
    /// The offset of the channel's registers.
    channel: usize,
    /// The list that the scaler had taken at the last interrupt, or [`NO_LIST`]
    /// if there was none since the flip began.
    taken: AtomicU32,
}

const NO_LIST: u32 = !0;

/// The list that shows the screen.
#[derive(Debug, PartialEq)]
struct ScreenList {
    start: usize,
    /// In words, with the word that ends it.
    len: usize,
    /// How many words from the start the buffer's address is.
    address: usize,
}

/// Find the display that shows `geometry` from the first of `buffers`, and get it
/// ready to flip between them.  An error leaves it as it is.
pub fn init(
    dt: &DeviceTree,
    geometry: &Geometry,
    buffers: [PhysAddr; 2],
) -> Result<&'static dyn Flip> {
    let scaler = dt.find_compatible_reg(SCALER, 0).ok_or("the board has no known scaler")?;
    let scaler = map_device_register(scaler, vm::PageSize::Page4K)?;
    let (display, channel) =
        Display::new(scaler, |channel| Ok(valve(dt, channel)?.0), geometry, buffers)?;
    let (_, intid) = valve(dt, channel)?;
    let display = DISPLAY.set(display).map_err(|_| "the display is already set up")?;
    gic::try_enable(intid, interrupt)?;
    Ok(display)
}

/// The registers and the GIC interrupt ID of the pixel valve that `channel` feeds.
/// The stock tree marks it disabled, though the firmware uses it.
fn valve(dt: &DeviceTree, channel: usize) -> Result<(PhysRange, usize)> {
    let node = dt.find_compatible(PIXEL_VALVES[channel]).next();
    let node = node.ok_or("the board has no known pixel valve")?;
    let range = dt.node_reg(node, 0).ok_or("the pixel valve has no registers")?;
    Ok((range, gic::intid_from_dt(dt, node, 0)?))
}

/// The HDMI port that shows the screen, if r9 drives the display.  Each channel of the
/// scaler feeds the port of its number.
pub fn port() -> Option<usize> {
    DISPLAY.get().map(|display| (display.channel - CHANNELS) / CHANNEL_LEN)
}

fn interrupt(_intid: usize) {
    if let Some(display) = DISPLAY.get() {
        display.interrupt();
        FLIPPED.wakeup();
    }
}

impl Flip for Display<Mmio> {
    fn show(&self, buffer: usize) -> Result<()> {
        self.flip(buffer, &|flipped| FLIPPED.tsleep(flipped, LIMIT_MS))
    }
}

impl<R: Registers> Display<R> {
    /// The display behind `scaler`, and which channel it is.  `valve` gives the
    /// registers of a channel's pixel valve.  All checks come before the first
    /// write.
    fn new(
        scaler: R,
        valve: impl Fn(usize) -> Result<PhysRange>,
        geometry: &Geometry,
        buffers: [PhysAddr; 2],
    ) -> Result<(Self, usize)> {
        if scaler.read32(0) != SCALER_ID {
            return Err("the scaler is not a known one");
        }
        let addresses = [address_word(buffers[0])?, address_word(buffers[1])?];
        let (channel, list) = find_channel(&scaler, geometry, addresses[0])?;
        let valve = scaler.map(valve(channel)?)?;
        if valve.read32(INTERRUPT_ENABLE) != 0 {
            return Err("the pixel valve's interrupts are in use");
        }
        for (to, address) in OUR_LISTS.into_iter().zip(addresses) {
            for word in 0..list.len {
                let value = if word == list.address {
                    address
                } else {
                    scaler.read32(list_word(list.start + word))
                };
                scaler.write32(list_word(to + word), value);
            }
        }
        let channel_regs = CHANNELS + CHANNEL_LEN * channel;
        Ok((Self { scaler, valve, channel: channel_regs, taken: AtomicU32::new(NO_LIST) }, channel))
    }

    /// Show `buffer`, and return when the scaler has stopped reading the other.
    /// If that takes too long, the scaler is told to stay with the other.
    fn flip(&self, buffer: usize, wait: &Wait) -> Result<()> {
        let [list, other] = [OUR_LISTS[buffer], OUR_LISTS[1 - buffer]].map(|list| list as u32);
        self.taken.store(NO_LIST, Ordering::Relaxed);
        complete_accesses();
        self.valve.write32_and_wait(INTERRUPT_STATUS, FRONT_PORCH);
        self.scaler.write32_and_wait(self.channel + NEXT_LIST, list);
        self.valve.write32_and_wait(INTERRUPT_ENABLE, FRONT_PORCH);
        let flipped = wait(&|| self.taken.load(Ordering::Acquire) == list);
        self.valve.write32_and_wait(INTERRUPT_ENABLE, 0);
        if flipped || self.current_list() == list {
            return Ok(());
        }
        self.scaler.write32_and_wait(self.channel + NEXT_LIST, other);
        Err("the display did not flip")
    }

    /// Clear the interrupt and note which list the scaler has taken.
    fn interrupt(&self) {
        self.valve.write32_and_wait(INTERRUPT_STATUS, FRONT_PORCH);
        self.taken.store(self.current_list(), Ordering::Release);
    }

    fn current_list(&self) -> u32 {
        self.scaler.read32(self.channel + CURRENT_LIST) & LIST_INDEX
    }
}

/// The offset of a word of the display lists.
fn list_word(index: usize) -> usize {
    LISTS + 4 * index
}

/// The word of a plane that holds a buffer's address.
fn address_word(buffer: PhysAddr) -> Result<u32> {
    u32::try_from(buffer.addr()).map_err(|_| "a buffer is above 4 GiB")
}

/// Find the running channel whose list has a plane of the size in `geometry` that
/// is read from `address`.
fn find_channel<R: Registers>(
    scaler: &R,
    geometry: &Geometry,
    address: u32,
) -> Result<(usize, ScreenList)> {
    for channel in 0..PIXEL_VALVES.len() {
        let registers = CHANNELS + CHANNEL_LEN * channel;
        if scaler.read32(registers + CHANNEL_STATUS) & STATUS_MODE != STATUS_MODE_RUNNING {
            continue;
        }
        let start = (scaler.read32(registers + CURRENT_LIST) & LIST_INDEX) as usize;
        if let Some(list) = find_plane(scaler, start, geometry, address)? {
            return Ok((channel, list));
        }
    }
    Err("no display list shows the framebuffer")
}

/// Walk the list at the word `start` to its end, and look for such a plane in it.
fn find_plane<R: Registers>(
    scaler: &R,
    start: usize,
    geometry: &Geometry,
    address: u32,
) -> Result<Option<ScreenList>> {
    let read = |word| scaler.read32(list_word(word));
    let size = (geometry.height - 1) << 16 | (geometry.width - 1);
    let mut found = None;
    let mut at = start;
    while at < OUR_LISTS[0].min(start + LIST_MAX) {
        let first = read(at);
        if first & ENTRY_END != 0 {
            let len = at + 1 - start;
            return Ok(found.map(|address| ScreenList { start, len, address }));
        }
        let len = (first >> ENTRY_LEN_SHIFT & ENTRY_LEN) as usize;
        if len == 0 {
            break;
        }
        if first & ENTRY_PLANE != 0
            && len >= PLANE_LEN
            && read(at + PLANE_SIZE) as usize == size
            && read(at + PLANE_ADDRESS_HIGH) & ADDRESS_HIGH == 0
            && read(at + PLANE_ADDRESS) == address
        {
            found = Some(at + PLANE_ADDRESS - start);
        }
        at += len;
    }
    Err("a display list does not end")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::rc::Rc;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    const HD: Geometry = Geometry { width: 1920, height: 1080, pitch: 7680 };
    const FIRST: u32 = 0x3f40_0000;
    const SECOND: u32 = 0x0120_0000;
    const BUFFERS: [PhysAddr; 2] = [PhysAddr::new(FIRST as u64), PhysAddr::new(SECOND as u64)];

    const VALVES: [u64; 2] = [0x10_7c41_0000, 0x10_7c41_1000];

    /// The firmware's list that shows the screen.
    const FIRMWARE_LIST: usize = 672;
    const FIRMWARE_LIST_LEN: usize = 257;

    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Write {
        Next(u32),
        Status(u32),
        Enable(u32),
    }

    /// The scaler, with the channel that shows the screen, and its pixel valve.
    struct Hardware {
        id: u32,
        channel: usize,
        lists: Vec<u32>,
        next: u32,
        current: u32,
        enable: u32,
        status: u32,
        /// The display has stopped starting frames.
        stopped: bool,
        writes: Vec<Write>,
        /// The words of the lists that were written.
        list_writes: Vec<usize>,
    }

    impl Hardware {
        /// As the firmware leaves it.
        fn new() -> Self {
            let mut lists = vec![0; 4096];
            lists[0] = ENTRY_END;
            for start in [32, 352, 672, 992] {
                for entry in 0..8 {
                    lists[start + 32 * entry] = 0x2000_0000;
                }
                lists[start + 256] = ENTRY_END;
            }
            lists[FIRMWARE_LIST..][..8].copy_from_slice(&[
                0x600c_c007,
                0,
                0xfff0,
                0x0437_077f,
                0x1234,
                0,
                FIRST,
                0x1e00,
            ]);
            Self {
                id: SCALER_ID,
                channel: 0,
                lists,
                next: FIRMWARE_LIST as u32,
                current: FIRMWARE_LIST as u32,
                enable: 0,
                status: 0,
                stopped: false,
                writes: vec![],
                list_writes: vec![],
            }
        }

        /// Start a frame, and return whether the pixel valve interrupts.
        fn frame(&mut self) -> bool {
            if !self.stopped {
                self.current = self.next;
                self.status |= FRONT_PORCH;
            }
            self.status & self.enable != 0
        }

        /// The address the frame that is shown comes from.
        fn shown(&self) -> u32 {
            self.lists[self.current as usize + PLANE_ADDRESS]
        }
    }

    type SharedHardware = Rc<RefCell<Hardware>>;

    struct FakeRegisters {
        hardware: SharedHardware,
        valve: bool,
    }

    impl Registers for FakeRegisters {
        fn read32(&self, offset: usize) -> u32 {
            let hardware = self.hardware.borrow();
            let channel = CHANNELS + CHANNEL_LEN * hardware.channel;
            match offset {
                INTERRUPT_ENABLE if self.valve => hardware.enable,
                INTERRUPT_STATUS if self.valve => hardware.status,
                _ if self.valve => panic!("a read of {offset:#x} in the pixel valve"),
                0 => hardware.id,
                LISTS..0x8000 => hardware.lists[(offset - LISTS) / 4],
                _ if offset == channel + NEXT_LIST => hardware.next,
                _ if offset == channel + CHANNEL_STATUS => 0x0005_4123,
                _ if offset == channel + CURRENT_LIST => 0xabc0_0000 | hardware.current,
                0x100..0x180 => 0,
                _ => panic!("a read of {offset:#x} in the scaler"),
            }
        }

        fn write32(&self, offset: usize, value: u32) {
            let mut hardware = self.hardware.borrow_mut();
            let channel = CHANNELS + CHANNEL_LEN * hardware.channel;
            let write = match offset {
                INTERRUPT_ENABLE if self.valve => {
                    hardware.enable = value;
                    Write::Enable(value)
                }
                INTERRUPT_STATUS if self.valve => {
                    hardware.status &= !value;
                    Write::Status(value)
                }
                LISTS..0x8000 if !self.valve => {
                    let word = (offset - LISTS) / 4;
                    hardware.lists[word] = value;
                    hardware.list_writes.push(word);
                    return;
                }
                _ if !self.valve && offset == channel + NEXT_LIST => {
                    hardware.next = value;
                    Write::Next(value)
                }
                _ => panic!("a write of {value:#x} to {offset:#x}"),
            };
            hardware.writes.push(write);
        }

        fn map(&self, range: PhysRange) -> Result<Self> {
            assert_eq!(range.start.addr(), VALVES[self.hardware.borrow().channel]);
            Ok(Self { hardware: self.hardware.clone(), valve: true })
        }
    }

    /// The registers of a channel's pixel valve in the stock tree, which Miri takes
    /// as given, because it reads the tree too slowly.
    fn stock_valve(channel: usize) -> Result<PhysRange> {
        if cfg!(miri) {
            return Ok(PhysRange::with_len(VALVES[channel], 0x1000));
        }
        Ok(valve(&DeviceTree::new(PI500_DTB).unwrap(), channel)?.0)
    }

    fn try_new(hardware: Hardware) -> (Result<Display<FakeRegisters>>, SharedHardware) {
        let hardware = Rc::new(RefCell::new(hardware));
        let scaler = FakeRegisters { hardware: hardware.clone(), valve: false };
        let channel = hardware.borrow().channel;
        let display = Display::new(scaler, stock_valve, &HD, BUFFERS);
        let display = display.map(|(display, found)| {
            assert_eq!(found, channel);
            display
        });
        (display, hardware)
    }

    fn assert_refused(hardware: Hardware, why: &str) {
        let (display, hardware) = try_new(hardware);
        assert_eq!(display.err(), Some(why));
        let hardware = hardware.borrow();
        assert!(hardware.writes.is_empty() && hardware.list_writes.is_empty());
    }

    /// Flip, with `before` run before each frame that starts while it waits.
    fn flip(
        display: &Display<FakeRegisters>,
        hardware: &SharedHardware,
        buffer: usize,
        before: impl Fn(&mut Hardware, usize),
    ) -> Result<()> {
        display.flip(buffer, &|flipped| {
            (0..6).any(|frame| {
                before(&mut hardware.borrow_mut(), frame);
                let interrupted = hardware.borrow_mut().frame();
                if interrupted {
                    display.interrupt();
                }
                flipped()
            })
        })
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_tree_gives_the_registers_and_interrupts() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let scaler = dt.find_compatible_reg(SCALER, 0).unwrap();
        assert_eq!(scaler, PhysRange::with_len(0x10_7c58_0000, 0x1_a000));
        assert_eq!(valve(&dt, 0), Ok((PhysRange::with_len(VALVES[0], 0x100), 133)));
        assert_eq!(valve(&dt, 1), Ok((PhysRange::with_len(VALVES[1], 0x100), 142)));

        let dt = DeviceTree::new(RPI4_DTB).unwrap();
        assert!(dt.find_compatible_reg(SCALER, 0).is_none());
        assert!(valve(&dt, 0).is_err());
    }

    #[test]
    fn the_firmwares_list_is_copied_for_each_buffer() {
        let before = Hardware::new().lists;
        let (display, hardware) = try_new(Hardware::new());
        assert!(display.is_ok());
        let hardware = hardware.borrow();
        assert!(hardware.writes.is_empty());
        assert_eq!(hardware.lists[..2048], before[..2048]);
        for (to, address) in OUR_LISTS.into_iter().zip([FIRST, SECOND]) {
            let mut want = before[FIRMWARE_LIST..][..FIRMWARE_LIST_LEN].to_vec();
            want[PLANE_ADDRESS] = address;
            assert_eq!(hardware.lists[to..][..FIRMWARE_LIST_LEN], want);
        }
        assert_eq!(hardware.list_writes.len(), 2 * FIRMWARE_LIST_LEN);
    }

    #[test]
    fn the_second_channel_is_found() {
        let (display, hardware) = try_new(Hardware { channel: 1, ..Hardware::new() });
        assert_eq!(
            flip(&display.unwrap_or_else(|err| panic!("{err}")), &hardware, 1, |_, _| {}),
            Ok(())
        );
        assert_eq!(hardware.borrow().shown(), SECOND);
    }

    #[test]
    fn a_display_that_is_not_as_expected_is_left_alone() {
        let hardware = Hardware::new;
        assert_refused(Hardware { id: 0, ..hardware() }, "the scaler is not a known one");
        let in_use = "the pixel valve's interrupts are in use";
        assert_refused(Hardware { enable: 1, ..hardware() }, in_use);

        let no_plane = "no display list shows the framebuffer";
        assert_refused(Hardware { current: 0, ..hardware() }, no_plane);
        for (word, value) in
            [(0, 0x200c_c007), (3, 0x0437_077e), (5, 1), (6, FIRST + 4096), (0, 0x470c_c007)]
        {
            let mut changed = hardware();
            changed.lists[FIRMWARE_LIST + word] = value;
            changed.lists[FIRMWARE_LIST + 7] = ENTRY_END;
            changed.lists[FIRMWARE_LIST + 32] = ENTRY_END;
            assert_refused(changed, no_plane);
        }
    }

    #[test]
    fn a_list_that_does_not_end_is_refused() {
        let endless = "a display list does not end";
        let mut zero = Hardware::new();
        zero.lists[FIRMWARE_LIST + 64] = 0;
        assert_refused(zero, endless);

        let mut long = Hardware::new();
        for word in (FIRMWARE_LIST + 32..4096).step_by(32) {
            long.lists[word] = 0x2000_0000;
        }
        assert_refused(long, endless);
        assert_refused(Hardware { current: 0xfff, ..Hardware::new() }, endless);
    }

    /// The flip waits for the frame that takes the list, though the interrupt was
    /// left over and a frame had started just before.
    #[test]
    fn a_flip_ends_when_the_list_is_in_use() {
        let (display, hardware) = try_new(Hardware { status: FRONT_PORCH, ..Hardware::new() });
        let display = display.unwrap_or_else(|err| panic!("{err}"));
        let late = |hardware: &mut Hardware, frame| {
            let list = OUR_LISTS[1] as u32;
            hardware.next = if frame == 0 { FIRMWARE_LIST as u32 } else { list };
        };
        assert_eq!(flip(&display, &hardware, 1, late), Ok(()));
        let expected = [
            Write::Status(FRONT_PORCH),
            Write::Next(3072),
            Write::Enable(FRONT_PORCH),
            Write::Status(FRONT_PORCH),
            Write::Status(FRONT_PORCH),
            Write::Enable(0),
        ];
        assert_eq!(hardware.borrow().writes, expected);
        assert_eq!(hardware.borrow().shown(), SECOND);

        for (buffer, address) in [(0, FIRST), (1, SECOND), (0, FIRST)] {
            hardware.borrow_mut().writes.clear();
            assert_eq!(flip(&display, &hardware, buffer, |_, _| {}), Ok(()));
            assert_eq!(hardware.borrow().shown(), address);
            assert_eq!(hardware.borrow().writes.len(), 5);
        }
    }

    /// A display that starts again after a flip gave up shows the old buffer.
    #[test]
    fn a_flip_that_never_comes_is_taken_back() {
        let (display, hardware) = try_new(Hardware { stopped: true, ..Hardware::new() });
        let display = display.unwrap_or_else(|err| panic!("{err}"));
        assert_eq!(flip(&display, &hardware, 1, |_, _| {}), Err("the display did not flip"));
        let expected = [
            Write::Status(FRONT_PORCH),
            Write::Next(3072),
            Write::Enable(FRONT_PORCH),
            Write::Enable(0),
            Write::Next(2048),
        ];
        assert_eq!(hardware.borrow().writes, expected);
        hardware.borrow_mut().stopped = false;
        hardware.borrow_mut().frame();
        assert_eq!(hardware.borrow().shown(), FIRST);
        assert_eq!(flip(&display, &hardware, 1, |_, _| {}), Ok(()));
        assert_eq!(hardware.borrow().shown(), SECOND);
    }

    /// The list was taken, but no interrupt said so.
    #[test]
    fn a_flip_without_its_interrupt_still_counts() {
        let (display, hardware) = try_new(Hardware::new());
        let display = display.unwrap_or_else(|err| panic!("{err}"));
        let silent = |hardware: &mut Hardware, _| hardware.enable = 0;
        assert_eq!(flip(&display, &hardware, 1, silent), Ok(()));
        assert_eq!(hardware.borrow().next, 3072);
    }
}
