//! Descriptors to test with, as hexadecimal bytes.

/// HID 1.11, E.1.
pub const E1_DEVICE: &str = "12 01 00 01 00 00 00 08 ff ff 01 00 00 01 04 0e 30 01";

/// HID 1.11, E.2 to E.5 and E.7 to E.9: a keyboard and a mouse in one configuration.
pub const E2_CONFIGURATION: &str = "
    09 02 3b 00 02 01 00 a0 32
    09 04 00 00 01 03 01 01 00
    09 21 01 01 00 01 22 3f 00
    07 05 81 03 08 00 0a
    09 04 01 00 01 03 01 02 00
    09 21 01 01 00 01 22 32 00
    07 05 82 03 08 00 0a";

/// HID 1.11, E.6.
pub const E6_KEYBOARD: &str = "
    05 01 09 06 a1 01 05 07 19 e0 29 e7 15 00 25 01 75 01 95 08 81 02 95 01 75 08 81 01
    95 05 75 01 05 08 19 01 29 05 91 02 95 01 75 03 91 01 95 06 75 08 15 00 25 65 05 07
    19 00 29 65 81 00 c0";

/// HID 1.11, E.10.
pub const E10_MOUSE: &str = "
    05 01 09 02 a1 01 09 01 a1 00 05 09 19 01 29 03 15 00 25 01 95 03 75 01 81 02 95 01
    75 05 81 01 05 01 09 30 09 31 15 81 25 7f 75 08 95 02 81 06 c0 c0";

/// HID 1.11, B.1, with 255 in the two bytes that it needs with a sign.
pub const B1_KEYBOARD: &str = "
    05 01 09 06 a1 01 75 01 95 08 05 07 19 e0 29 e7 15 00 25 01 81 02 95 01 75 08 81 01
    95 05 75 01 05 08 19 01 29 05 91 02 95 01 75 03 91 01 95 06 75 08 15 00 26 ff 00 05 07
    19 00 29 ff 81 00 c0";

/// HID 1.11, 8.5: a mouse with a report ID.  The example gives its padding no count of 1,
/// though its text says 5 bits; here it has one.
pub const S85_MOUSE: &str = "
    05 01 09 02 a1 01 09 01 a1 00 85 0a 09 30 09 31 15 81 25 7f 75 08 95 02 81 06 15 00
    25 01 95 03 75 01 05 09 19 01 29 03 81 02 95 01 75 05 81 01 c0 c0";

/// HID 1.11, D.1: a joystick, with Push and Pop.
pub const D1_JOYSTICK: &str = "
    05 01 09 04 a1 01 05 01 09 01 a1 00 15 81 25 7f 75 08 95 02 a4 09 30 09 31 81 02 09 39
    15 00 25 03 35 00 46 0e 01 65 14 95 01 75 04 81 42 15 00 25 01 95 02 75 01 05 09 19 01
    29 02 65 00 81 02 c0 19 03 29 04 81 02 b4 09 bb 95 01 81 02 c0";

/// QEMU's usb-kbd.
pub const QEMU_KEYBOARD: &str = "
    05 01 09 06 a1 01 75 01 95 08 05 07 19 e0 29 e7 15 00 25 01 81 02 95 01 75 08 81 01
    95 05 75 01 05 08 19 01 29 05 91 02 95 01 75 03 91 01 95 06 75 08 15 00 25 ff 05 07 19
    00 29 ff 81 00 c0";

pub const QEMU_KEYBOARD_DEVICE: &str = "12 01 00 02 00 00 00 08 27 06 01 00 00 00 01 04 0b 01";

pub const QEMU_KEYBOARD_CONFIGURATION: &str = "
    09 02 22 00 01 01 08 a0 32 09 04 00 00 01 03 01 01 00 09 21 11 01 00 01 22 3f 00
    07 05 81 03 08 00 0a";

/// QEMU's usb-mouse.
pub const QEMU_MOUSE: &str = "
    05 01 09 02 a1 01 09 01 a1 00 05 09 19 01 29 05 15 00 25 01 95 05 75 01 81 02 95 01
    75 03 81 01 05 01 09 30 09 31 09 38 15 81 25 7f 75 08 95 03 81 06 c0 c0";

/// Its HID descriptor gives version 0.01.
pub const QEMU_MOUSE_CONFIGURATION: &str = "
    09 02 22 00 01 01 06 a0 32 09 04 00 00 01 03 01 02 00 09 21 01 00 00 01 22 34 00
    07 05 81 03 04 00 0a";

/// QEMU's usb-tablet.
pub const QEMU_TABLET: &str = "
    05 01 09 02 a1 01 09 01 a1 00 05 09 19 01 29 05 15 00 25 01 95 05 75 01 81 02 95 01
    75 03 81 01 05 01 09 30 09 31 15 00 26 ff 7f 35 00 46 ff 7f 75 10 95 02 81 02 05 01 09
    38 15 81 25 7f 35 00 45 00 75 08 95 01 81 06 c0 c0";

/// QEMU's usb-hub.
pub const QEMU_HUB: &str = "0a 29 08 0a 00 01 00 00 00 ff";

pub const QEMU_HUB_CONFIGURATION: &str = "
    09 02 19 00 01 01 00 e0 00 09 04 00 00 01 09 00 00 00 07 05 81 03 02 00 ff";

/// Made here: a device like the keyboard that is expected.  A boot keyboard, an interface
/// for a mouse, media keys and all keys at once, and one of its vendor's, with an
/// association before the last two.
pub const MANY_CONFIGURATION: &str = "
    09 02 63 00 03 01 00 a0 fa
    09 04 00 00 01 03 01 01 00  09 21 11 01 00 01 22 3f 00  07 05 81 03 08 00 01
    08 0b 01 02 03 00 00 00
    09 04 01 00 01 03 00 00 00  09 21 11 01 00 01 22 a8 00  07 05 82 03 20 00 01
    09 04 02 00 02 03 00 00 00  09 21 11 01 00 01 22 22 00  07 05 83 03 20 00 01
    07 05 04 03 20 00 01";

/// Made here: its second interface.  Report 2 is a mouse with 5 buttons and two wheels, 3
/// is power, 4 is media keys, and 6 has a bit for each key.
pub const MANY_REPORTS: &str = "
    05 01 09 02 a1 01 85 02 09 01 a1 00
      05 09 19 01 29 05 15 00 25 01 95 05 75 01 81 02 95 01 75 03 81 01
      05 01 09 30 09 31 15 81 25 7f 95 02 75 08 81 06
      09 38 95 01 81 06
      05 0c 0a 38 02 81 06
    c0 c0
    05 01 09 80 a1 01 85 03 19 01 2a b7 00 15 01 26 b7 00 95 01 75 10 81 00 c0
    05 0c 09 01 a1 01 85 04 19 01 2a a0 02 15 01 26 a0 02 95 01 75 10 81 00 c0
    05 01 09 06 a1 01 85 06
      05 07 19 e0 29 e7 15 00 25 01 95 08 75 01 81 02
      19 00 29 ef 95 f0 75 01 81 02
      05 08 19 01 29 05 95 05 75 01 91 02 95 01 75 03 91 01
    c0";

/// Made here: six keys in report 1 and all keys in report 2 of one interface.
pub const TWO_KEY_REPORTS: &str = "
    05 01 09 06 a1 01 85 01
      05 07 19 e0 29 e7 15 00 25 01 95 08 75 01 81 02
      19 00 2a ff 00 15 00 26 ff 00 95 06 75 08 81 00
    c0
    05 01 09 06 a1 01 85 02
      05 07 19 e0 29 e7 15 00 25 01 95 08 75 01 81 02
      19 04 29 73 95 70 81 02
    c0";
