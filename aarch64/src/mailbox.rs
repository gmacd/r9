//! The Raspberry Pi firmware's mailbox, used to ask about the board.

use core::arch::asm;
use core::fmt;

use crate::deviceutil::{self, map_device_register};
use crate::io::Mmio;
use crate::vm;
use port::Result;
use port::fdt::DeviceTree;
use port::mcslock::Lock;
use port::mem::PhysRange;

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
    fn exchange(&self, message: &Message) -> Message {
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
    GetBoardModel = 0x0001_0001,
    GetBoardRevision = 0x0001_0002,
    GetBoardMacAddress = 0x0001_0003,
    GetBoardSerial = 0x0001_0004,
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
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::NoMailbox => write!(f, "no mailbox"),
            Error::Refused(code) => write!(f, "request refused, code {code:#010x}"),
            Error::Unanswered(code) => write!(f, "not answered, code {code:#010x}"),
        }
    }
}

/// The message that asks for the value of `tag`.
fn request_message(tag: TagId) -> Message {
    let size = size_of::<Message>() as u32;
    let value_size = (VALUE_WORDS * size_of::<u32>()) as u32;
    [size, 0, tag as u32, value_size, 0, 0, 0, 0]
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
    let response = MAILBOX
        .with(|mailbox| mailbox.as_ref().map(|mb| mb.exchange(&request_message(tag))))
        .ok_or(Error::NoMailbox)?;
    response_value(&response, len)
}

pub fn get_firmware_revision() -> Answer<u32> {
    get(TagId::GetFirmwareRevision, 4).map(|[revision, _]| revision)
}

pub fn get_board_model() -> Answer<u32> {
    get(TagId::GetBoardModel, 4).map(|[model, _]| model)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn request_describes_its_whole_length() {
        let message = request_message(TagId::GetBoardSerial);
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

    #[test]
    fn values_are_decoded() {
        let mac = MacAddress::from_value([0x0033_2211, 0xffff_5544]);
        assert_eq!(mac.0, [0x11, 0x22, 0x33, 0x00, 0x44, 0x55]);
        assert_eq!(serial_from_value([0x89ab_cdef, 0x0123_4567]), 0x0123_4567_89ab_cdef);
    }
}
