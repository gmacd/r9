//! The Raspberry Pi firmware's mailbox, used to ask about the board.

use core::arch::asm;
use core::fmt;

use crate::deviceutil::{self, map_device_register};
use crate::io::Mmio;
use crate::vm;
use port::Result;
use port::fdt::DeviceTree;
use port::mcslock::Lock;
use port::mem::{PAGE_SIZE_4K, PhysRange};
use port::screen::Geometry;

#[cfg(not(test))]
use port::println;

const MBOX_READ: usize = 0x00;
const MBOX_STATUS: usize = 0x18;
const MBOX_WRITE: usize = 0x20;

const MBOX_FULL: u32 = 0x8000_0000;
const MBOX_EMPTY: u32 = 0x4000_0000;

static MAILBOX: Lock<Option<Mailbox>> = Lock::new("mailbox", None);

/// Mailbox init.  Mainly initialises a lock to ensure only one mailbox request
/// can be made at a time.  A machine with no mailbox node, such as QEMU's
/// `virt`, leaves the mailbox uninitialised, which is not an error.
pub fn init(dt: &DeviceTree) {
    match Mailbox::new(dt) {
        Ok(mbox) => {
            MAILBOX.with(|mailbox| *mailbox = Some(mbox));
        }
        Err(msg) => {
            println!("can't initialise mailbox: {msg:?}");
        }
    }
}

/// Whether a mailbox was found and initialised.  Board information can only
/// be read when this is true.
pub fn present() -> bool {
    MAILBOX.with(|mailbox| mailbox.is_some())
}

/// https://developer.arm.com/documentation/ddi0306/b/CHDGHAIG
/// https://github.com/raspberrypi/firmware/wiki/Mailbox-property-interface
struct Mailbox {
    mbox: Mmio,
    /// The page that holds the message, mapped as device memory.
    buf: Mmio,
    /// The page's physical address, which the mailbox takes in 32 bits.
    buf_pa: u32,
}

impl Mailbox {
    fn new(dt: &DeviceTree) -> Result<Self> {
        let mbox_physrange = Self::find_mbox_physrange(dt)?;
        let mbox = match map_device_register(mbox_physrange, vm::PageSize::Page4K) {
            Ok(mbox) => mbox,
            Err(msg) => {
                println!("can't map mailbox {msg:?}");
                return Err("can't create mailbox");
            }
        };

        // Allocate a page of device memory for the mailbox request/response buffer
        // TODO Split this into multiple buffers to allow parallel requests.
        let (buf_virtrange, buf_physrange) = deviceutil::alloc_device_page(vm::PageSize::Page4K)?;
        let buf_pa = u32::try_from(buf_physrange.start.addr())
            .map_err(|_| "mailbox buffer is out of the firmware's reach")?;
        // SAFETY: the page was just mapped as device memory, for this alone.
        let buf = unsafe { Mmio::new(buf_virtrange) };

        Ok(Mailbox { mbox, buf, buf_pa })
    }

    /// Get the physical range required for this device
    fn find_mbox_physrange(dt: &DeviceTree) -> Result<PhysRange> {
        dt.find_compatible_reg("brcm,bcm2835-mbox", 0).ok_or("can't find mbox")
    }

    /// Send `message` to the firmware, and return what it left in its place.
    fn exchange<const N: usize>(&self, message: &[u32; N]) -> [u32; N] {
        const { assert!(N * size_of::<u32>() <= PAGE_SIZE_4K) };
        for (i, word) in message.iter().enumerate() {
            self.buf.write32(i * 4, *word);
        }
        // The firmware must find the whole message once it hears of it.
        // SAFETY: a barrier has no other effect.
        unsafe { asm!("dsb sy", options(nostack, preserves_flags)) };

        // Read status register until full flag not set
        while (self.mbox.read32(MBOX_STATUS) & MBOX_FULL) != 0 {}

        // Write the request address combined with the channel to the write register
        let r = (self.buf_pa & !0xF) | CHANNEL_ARM_TO_VC;
        self.mbox.write32(MBOX_WRITE, r);

        // Wait for response
        // FIXME: two infinite loops - could go awry
        loop {
            while (self.mbox.read32(MBOX_STATUS) & MBOX_EMPTY) != 0 {}
            if self.mbox.read32(MBOX_READ) == r {
                break;
            }
        }

        // Don't read the answer from before the firmware said it was there.
        // SAFETY: a barrier has no other effect.
        unsafe { asm!("dsb sy", options(nostack, preserves_flags)) };
        core::array::from_fn(|i| self.buf.read32(i * 4))
    }
}

/// The mailbox channel for property requests from the Arm cores.
const CHANNEL_ARM_TO_VC: u32 = 8;

/// The size of the value buffer in a message.  It fits the longest value we
/// ask for.  The protocol lets a buffer be longer than its value.
const VALUE_WORDS: usize = 2;

/// A property message with one tag, as 32-bit words:
///
/// | Word | Request | Response |
/// |---|---|---|
/// | 0 | size of the whole message in bytes | |
/// | 1 | 0 | `RESPONSE_OK`, or an error |
/// | 2 | tag ID | |
/// | 3 | size of the value buffer in bytes | |
/// | 4 | 0 | `TAG_ANSWERED` plus the value's length in bytes |
/// | 5, 6 | 0 | the value |
/// | 7 | 0, the end tag | |
///
/// <https://github.com/raspberrypi/firmware/wiki/Mailbox-property-interface>
type Message = [u32; 6 + VALUE_WORDS];

/// Message word 1 when the firmware has processed the request.
const RESPONSE_OK: u32 = 0x8000_0000;

/// Bit 31 of message word 4: the firmware has answered the tag.
const TAG_ANSWERED: u32 = 1 << 31;

/// The mailbox property interface's tag ids.  The `Get` prefix is the
/// protocol's own: these tags read values, and a future Set tag would write
/// them, so the prefix says what each tag does.
#[allow(clippy::enum_variant_names)]
#[repr(u32)]
#[derive(Debug, Clone, Copy)]
enum TagId {
    GetFirmwareRevision = 0x0000_0001,
    GetBoardRevision = 0x0001_0002,
    GetBoardMacAddress = 0x0001_0003,
    GetBoardSerial = 0x0001_0004,
    GetPhysicalSize = 0x0004_0003,
    GetClockState = 0x0003_0001,
    GetClockRate = 0x0003_0002,
    GetMeasuredClockRate = 0x0003_0047,
}

/// A value from the firmware, or why there is none.
type Answer<T> = core::result::Result<T, Error>;

/// Why the firmware gave no value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// There is no mailbox.
    NoMailbox,
    /// The firmware refused the message, with this response code.
    Refused(u32),
    /// The firmware did not answer the tag, or its answer is too short.  This
    /// is the tag's response code.
    Unanswered(u32),
    /// The firmware kept this pixel order, not the one asked for.
    PixelOrder(u32),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::NoMailbox => write!(f, "no mailbox"),
            Error::Refused(code) => write!(f, "request refused, code {code:#010x}"),
            Error::Unanswered(code) => write!(f, "not answered, code {code:#010x}"),
            Error::PixelOrder(order) => write!(f, "pixel order {order}"),
        }
    }
}

/// The message that asks for the value of `tag`, of the thing that `id` names.
fn request_message(tag: TagId, id: u32) -> Message {
    let size = size_of::<Message>() as u32;
    let value_size = (VALUE_WORDS * size_of::<u32>()) as u32;
    [size, 0, tag as u32, value_size, 0, id, 0, 0]
}

/// The value in a response, if the firmware gave at least `len` bytes of it.
fn response_value(response: &Message, len: u32) -> Answer<[u32; VALUE_WORDS]> {
    let [_, code, _, _, tag_code, low, high, _] = *response;
    if code != RESPONSE_OK {
        return Err(Error::Refused(code));
    }
    if tag_code & TAG_ANSWERED == 0 || tag_code & !TAG_ANSWERED < len {
        return Err(Error::Unanswered(tag_code));
    }
    Ok([low, high])
}

/// Ask the firmware for the value of `tag`, which is `len` bytes long.
fn get(tag: TagId, len: u32) -> Answer<[u32; VALUE_WORDS]> {
    get_of(tag, 0, len)
}

/// Ask the firmware for the value that `tag` has for `id`.
fn get_of(tag: TagId, id: u32, len: u32) -> Answer<[u32; VALUE_WORDS]> {
    let response = MAILBOX
        .with(|mailbox| mailbox.as_ref().map(|mb| mb.exchange(&request_message(tag, id))))
        .ok_or(Error::NoMailbox)?;
    response_value(&response, len)
}

pub fn get_firmware_revision() -> Answer<u32> {
    get(TagId::GetFirmwareRevision, 4).map(|[revision, _]| revision)
}

pub fn get_board_revision() -> Answer<u32> {
    get(TagId::GetBoardRevision, 4).map(|[revision, _]| revision)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MacAddress([u8; 6]);

impl MacAddress {
    /// The address in a response's value, which holds it in network order.
    fn from_value([low, high]: [u32; VALUE_WORDS]) -> Self {
        let [a, b, c, d] = low.to_le_bytes();
        let [e, f, ..] = high.to_le_bytes();
        Self([a, b, c, d, e, f])
    }
}

impl fmt::Display for MacAddress {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [a, b, c, d, e, f] = self.0;
        write!(out, "{a:02x}:{b:02x}:{c:02x}:{d:02x}:{e:02x}:{f:02x}")
    }
}

pub fn get_board_macaddr() -> Answer<MacAddress> {
    get(TagId::GetBoardMacAddress, 6).map(MacAddress::from_value)
}

/// The serial number in a response's value: 64 bits, low half first.
fn serial_from_value([low, high]: [u32; VALUE_WORDS]) -> u64 {
    (high as u64) << 32 | low as u64
}

pub fn get_board_serial() -> Answer<u64> {
    get(TagId::GetBoardSerial, 8).map(serial_from_value)
}

/// A clock that the firmware runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Clock {
    pub on: bool,
    /// In Hz.
    pub rate: u32,
    /// In Hz, if the firmware can measure it.
    pub measured: Option<u32>,
}

/// Bits of a clock's state.
const CLOCK_ON: u32 = 1 << 0;
const NO_SUCH_CLOCK: u32 = 1 << 1;

pub fn get_clock(id: u32) -> Answer<Clock> {
    let [_, state] = get_of(TagId::GetClockState, id, 8)?;
    let [_, rate] = get_of(TagId::GetClockRate, id, 8)?;
    let measured = get_of(TagId::GetMeasuredClockRate, id, 8).ok().map(|[_, rate]| rate);
    Ok(Clock { on: state & (CLOCK_ON | NO_SUCH_CLOCK) == CLOCK_ON, rate, measured })
}

const GET_EDID_BLOCK: u32 = 0x0003_0020;

/// The bytes of a block of the display's EDID.
pub const EDID_BLOCK_LEN: usize = 128;

/// A block of the EDID of the display, as words with the first byte lowest.
pub fn get_edid_block(block: u32) -> Answer<[u32; EDID_BLOCK_LEN / 4]> {
    const VALUE: usize = 5;
    const WORDS: usize = VALUE + 2 + EDID_BLOCK_LEN / 4 + 1;
    let mut message = [0; WORDS];
    message[0] = size_of_val(&message) as u32;
    message[2] = GET_EDID_BLOCK;
    message[3] = (8 + EDID_BLOCK_LEN) as u32;
    message[VALUE] = block;
    let response = MAILBOX
        .with(|mailbox| mailbox.as_ref().map(|mb| mb.exchange(&message)))
        .ok_or(Error::NoMailbox)?;
    if response[1] != RESPONSE_OK {
        return Err(Error::Refused(response[1]));
    }
    if response[4] & TAG_ANSWERED == 0 || response[VALUE + 1] != 0 {
        return Err(Error::Unanswered(response[4]));
    }
    Ok(core::array::from_fn(|i| response[VALUE + 2 + i]))
}

/// The firmware's framebuffer: the screen's sizes, and the memory it shows.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Framebuffer {
    pub geometry: Geometry,
    pub memory: PhysRange,
}

/// The tags of a framebuffer request, which only work together in one message,
/// in this order.
const SET_PHYSICAL_SIZE: u32 = 0x0004_8003;
const SET_VIRTUAL_SIZE: u32 = 0x0004_8004;
const SET_DEPTH: u32 = 0x0004_8005;
const SET_PIXEL_ORDER: u32 = 0x0004_8006;
const ALLOCATE: u32 = 0x0004_0001;
const GET_PITCH: u32 = 0x0004_0008;

/// The pixel order with blue in a pixel's low byte, as [`port::screen::PIXEL_LEN`]
/// says.
const BLUE_LOW: u32 = 0;

/// The alignment asked for the framebuffer, so that it can be mapped.
const FRAMEBUFFER_ALIGN: u32 = PAGE_SIZE_4K as u32;

/// The Arm cores' address in an address the firmware gives, whose bits 31:30 can
/// say how the VideoCore caches it.
const ARM_ADDRESS: u32 = 0x3fff_ffff;

type FramebufferMessage = [u32; 31];

fn framebuffer_request([width, height]: [u32; VALUE_WORDS]) -> FramebufferMessage {
    let size = size_of::<FramebufferMessage>() as u32;
    #[rustfmt::skip]
    let message = [
        size, 0,
        SET_PHYSICAL_SIZE, 8, 0, width, height,
        SET_VIRTUAL_SIZE, 8, 0, width, height,
        SET_DEPTH, 4, 0, 32,
        SET_PIXEL_ORDER, 4, 0, BLUE_LOW,
        ALLOCATE, 8, 0, FRAMEBUFFER_ALIGN, 0,
        GET_PITCH, 4, 0, 0,
        0, 0,
    ];
    message
}

/// The framebuffer in the firmware's response.  The Pi 500+ keeps the depth that
/// `config.txt` sets and still says it changed it, so the depth isn't used.
fn framebuffer_from_response(response: &FramebufferMessage) -> Answer<Framebuffer> {
    if response[1] != RESPONSE_OK {
        return Err(Error::Refused(response[1]));
    }
    for (tag_code, len) in [(4, 8), (18, 4), (22, 8), (27, 4)] {
        let code = response[tag_code];
        if code & TAG_ANSWERED == 0 || code & !TAG_ANSWERED < len {
            return Err(Error::Unanswered(code));
        }
    }
    if response[19] != BLUE_LOW {
        return Err(Error::PixelOrder(response[19]));
    }
    let [width, height, pitch] = [5, 6, 28].map(|word| response[word] as usize);
    let memory = PhysRange::with_len((response[23] & ARM_ADDRESS).into(), response[24] as usize);
    Ok(Framebuffer { geometry: Geometry { width, height, pitch }, memory })
}

/// Ask for a framebuffer of the display's own size.
pub fn get_framebuffer() -> Answer<Framebuffer> {
    let size = get(TagId::GetPhysicalSize, 8)?;
    let response = MAILBOX
        .with(|mailbox| mailbox.as_ref().map(|mb| mb.exchange(&framebuffer_request(size))))
        .ok_or(Error::NoMailbox)?;
    framebuffer_from_response(&response)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn request_describes_its_whole_length() {
        let message = request_message(TagId::GetBoardSerial, 0);
        assert_eq!(size_of_val(&message), 32);
        assert_eq!(message, [32, 0, 0x0001_0004, 8, 0, 0, 0, 0]);
    }

    #[test]
    fn response_is_checked() {
        let response = |code, tag_code| [32, code, 0x0001_0002, 8, tag_code, 0xe0_4190, 7, 0];
        assert_eq!(response_value(&response(RESPONSE_OK, 0x8000_0004), 4), Ok([0xe0_4190, 7]));
        // Longer than asked for is fine, shorter is not.
        assert!(response_value(&response(RESPONSE_OK, 0x8000_0008), 4).is_ok());
        let short = response_value(&response(RESPONSE_OK, 0x8000_0004), 8);
        assert_eq!(short, Err(Error::Unanswered(0x8000_0004)));
        assert_eq!(response_value(&response(RESPONSE_OK, 0), 4), Err(Error::Unanswered(0)));
        assert_eq!(response_value(&response(RESPONSE_OK, 4), 4), Err(Error::Unanswered(4)));
        // Untouched, and the firmware's parse error.
        for code in [0, 0x8000_0001] {
            assert_eq!(response_value(&response(code, 0x8000_0004), 4), Err(Error::Refused(code)));
        }
    }

    /// What the Pi 500+ answers with `framebuffer_depth=32` in `config.txt`.
    fn framebuffer_response() -> FramebufferMessage {
        let mut response = framebuffer_request([1920, 1080]);
        response[1] = RESPONSE_OK;
        for (word, len) in [(4, 8), (9, 8), (14, 4), (18, 4), (22, 8), (27, 4)] {
            assert_eq!(response[word], 0);
            response[word] = TAG_ANSWERED | len;
        }
        response[23..25].copy_from_slice(&[0x3f40_0000, 0x7e_9000]);
        response[28] = 7680;
        response
    }

    #[test]
    fn a_framebuffer_is_decoded() {
        let mut response = framebuffer_response();
        let framebuffer = framebuffer_from_response(&response).unwrap();
        assert_eq!(framebuffer.geometry, Geometry { width: 1920, height: 1080, pitch: 7680 });
        assert_eq!(framebuffer.memory, PhysRange::with_len(0x3f40_0000, 0x7e_9000));
        assert_eq!(framebuffer.geometry.check(&framebuffer.memory), Ok(()));
        // The same memory, by an address of the VideoCore's.
        response[23] |= 0xc000_0000;
        assert_eq!(framebuffer_from_response(&response), Ok(framebuffer));
    }

    #[test]
    fn a_framebuffer_the_firmware_did_not_give_is_an_error() {
        for word in [4, 18, 22, 27] {
            let mut response = framebuffer_response();
            response[word] = 0;
            assert_eq!(framebuffer_from_response(&response), Err(Error::Unanswered(0)));
        }
        let mut response = framebuffer_response();
        response[1] = 0x8000_0001;
        assert_eq!(framebuffer_from_response(&response), Err(Error::Refused(0x8000_0001)));
        let mut response = framebuffer_response();
        response[19] = 1;
        assert_eq!(framebuffer_from_response(&response), Err(Error::PixelOrder(1)));
    }

    #[test]
    fn values_are_decoded() {
        let mac = MacAddress::from_value([0x0033_2211, 0xffff_5544]);
        assert_eq!(mac.0, [0x11, 0x22, 0x33, 0x00, 0x44, 0x55]);
        assert_eq!(serial_from_value([0x89ab_cdef, 0x0123_4567]), 0x0123_4567_89ab_cdef);
    }
}
