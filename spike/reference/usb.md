# USB descriptors, requests, HID reports and key maps

Taken on 2026-12-28 from the documents below, in our own words. This sheet, not
memory, is what `lib/usb` is checked against. "Silent" marks what a document
doesn't say, and the choice that `lib/usb` makes there.

| Short | Document | From |
|---|---|---|
| USB | Universal Serial Bus Specification 2.0, chapters 9 and 11 | usb.org, `usb_20_20250603.zip`, `usb_20.pdf` |
| IAD | USB ECN: Interface Association Descriptors | the same archive |
| HID | Device Class Definition for HID 1.11 | usb.org, `hid1_11.pdf` |
| HUT | HID Usage Tables 1.5 | usb.org, `hut1_5.pdf` |
| UK, US | Microsoft's keyboard layout reference, `kbduk` and `kbdus` | learn.microsoft.com/globalization/keyboards; Ctrl, AltGr and scan codes from kbdlayout.info, which prints the same tables |
| keyboard(6) | Plan 9's manual page | 9p.io/magic/man2html/6/keyboard |
| QEMU | what QEMU 10.2.1's own devices answered to requests | read from the running devices, section 10 |

Integers are little-endian (HID 5.8 for reports; USB 8.1 for the rest).

## 1. The setup packet (USB 9.3)

Eight bytes: `bmRequestType[1] bRequest[1] wValue[2] wIndex[2] wLength[2]`.

- `bmRequestType`: bit 7 is the direction, 1 to the host. Bits 6..5 the type: 0
  standard, 1 class, 2 vendor. Bits 4..0 the recipient: 0 device, 1 interface, 2
  endpoint, 3 other. With `wLength` 0 the direction is ignored.
- `wIndex` for an endpoint: bits 3..0 the number, bit 7 the direction, 1 for IN.
  For an interface: its number in the low byte.
- `wLength` is the most that a device may send. It may send less.

Standard requests (9.4, tables 9-3 and 9-4):

| Request | Type | bRequest | wValue | wIndex | wLength |
|---|---|---|---|---|---|
| CLEAR_FEATURE | 00, 01, 02 | 1 | feature | 0, interface, endpoint | 0 |
| SET_ADDRESS | 00 | 5 | address | 0 | 0 |
| GET_DESCRIPTOR | 80 | 6 | type << 8, index | 0 or language | length |
| SET_CONFIGURATION | 00 | 9 | configuration value | 0 | 0 |
| SET_INTERFACE | 01 | 11 | alternate setting | interface | 0 |

ENDPOINT_HALT is feature 0, for an endpoint (table 9-6). SET_ADDRESS is the
controller's to send on xHCI, so `lib/usb` doesn't build it.

## 2. Descriptors (USB 9.5, 9.6)

Each begins `bLength[1] bDescriptorType[1]`. One shorter than its definition is
invalid and rejected. One longer is accepted, its extra bytes ignored, and the
next is found by the length it gives (9.5).

Types (table 9-5): 1 device, 2 configuration, 3 string, 4 interface, 5 endpoint, 6
device qualifier, 7 other speed. 11 is an interface association (IAD). 0x21 HID,
0x22 report, 0x23 physical (HID 7.1). 0x29 hub (USB 11.23.2.1).

**Device**, 18 bytes (table 9-8): `bcdUSB[2]` at 2, class, subclass, protocol at 4, 5,
6, `bMaxPacketSize0` at 7 (8, 16, 32 or 64 only), `idVendor[2]` 8, `idProduct[2]` 10,
`bcdDevice[2]` 12, string indexes for maker, product and serial number at 14, 15,
16, `bNumConfigurations` 17. Class 0: each interface has its own.

**Configuration**, 9 bytes (table 9-10): `wTotalLength[2]` at 2, `bNumInterfaces` 4,
`bConfigurationValue` 5, string 6, `bmAttributes` 7 (bit 6 self powered, bit 5 remote
wakeup, bit 7 always 1), `bMaxPower` 8 in units of 2 mA. The request for it returns
all of its interfaces and endpoints with it, `wTotalLength` bytes: an interface, what
belongs to it, its endpoints, then the next (9.4.3). Class descriptors follow
the standard one they extend.

**Interface**, 9 bytes (table 9-12): number 2, alternate setting 3, `bNumEndpoints` 4
without endpoint 0, class 5, subclass 6, protocol 7, string 8. Each alternate
setting is an interface descriptor of its own with the same number; 0 is what a
device starts with (9.6.5). An association (IAD) comes before the interfaces that it
joins, so it falls after the endpoints of the interface before.

**Endpoint**, 7 bytes (table 9-13): address 2 (bits 3..0 number, bit 7 IN), `bmAttributes`
3 (bits 1..0: 0 control, 1 isochronous, 2 bulk, 3 interrupt), `wMaxPacketSize[2]` 4
(bits 10..0 bytes; bits 12..11 further transactions in a microframe), `bInterval` 6.
There is never one for endpoint 0. The interval of an interrupt endpoint is 1 to
255 ms at full speed, 10 to 255 ms at low speed (5.7.4; table 9-13 says 1 to 255, and
`lib/usb` takes that, as a device is promised to be polled no later than it asked), and
2^(n-1) units of 125 µs, n from 1 to 16, at high speed. Reserved bits are ignored.
Isochronous ones have 2^(n-1) frames at full speed
and microframes at high speed, n from 1 to 16, and don't exist at low speed (5.6.4).
Only 0 to 2 further transactions are allowed, and only at high speed; 3 is reserved.
Silent on an interval that isn't allowed, such as 0: `lib/usb` takes the nearest that is.

**String** (9.6.7): UTF-16 to the end of the descriptor, with no final zero. Index 0
gives the languages, two bytes each. Silent on an odd length: an error here.

The counts `bNumInterfaces` and `bNumEndpoints` say nothing that the list doesn't.
Silent on what to do when they disagree: `lib/usb` goes by the list.

## 3. Hubs (USB 11.23, 11.24)

A hub is class 9, with one interface and one interrupt IN endpoint, the status change
endpoint (11.12.1, 11.23.1).

**Hub descriptor** (table 11-13): `bDescLength`, type 0x29, `bNbrPorts` 2,
`wHubCharacteristics[2]` 3, `bPwrOn2PwrGood` 5 in units of 2 ms, `bHubContrCurrent` 6 in
mA, then `DeviceRemovable`, a bit for each port with bit 0 unused, 1 for a device
that can't be removed, in whole bytes; and as many bytes again for
`PortPwrCtrlMask`, all ones, for old software.
Characteristics: bits 1..0 power switching (0 all together, 1 each port, 2 and 3
none), bit 2 compound, bits 4..3 over-current (0 all together, 1 each port, 2 and
3 none), bits 6..5 the translator's think time (8, 16, 24 or 32 full speed bit
times), bit 7 indicators.

Requests (tables 11-15 to 11-17):

| Request | Type | bRequest | wValue | wIndex | wLength |
|---|---|---|---|---|---|
| ClearHubFeature | 20 | 1 | feature | 0 | 0 |
| ClearPortFeature | 23 | 1 | feature | port | 0 |
| ClearTTBuffer | 23 | 8 | what is buffered, see below | port, or 1 | 0 |
| GetHubDescriptor | A0 | 6 | 0x2900 | 0 | length |
| GetHubStatus | A0 | 0 | 0 | 0 | 4 |
| GetPortStatus | A3 | 0 | 0 | port | 4 |
| SetPortFeature | 23 | 3 | feature | port | 0 |

Ports count from 1. Hub features: C_HUB_LOCAL_POWER 0, C_HUB_OVER_CURRENT 1. Port
features: CONNECTION 0, ENABLE 1, SUSPEND 2, OVER_CURRENT 3, RESET 4, POWER 8, LOW_SPEED
9, C_CONNECTION 16, C_ENABLE 17, C_SUSPEND 18, C_OVER_CURRENT 19, C_RESET 20, TEST
21, INDICATOR 22. A host sets only RESET, SUSPEND, POWER, TEST and INDICATOR, and
never sets ENABLE: a reset enables the port (11.24.2.7.1.2).

**Status** is two words, state and then changes. Hub (tables 11-19, 11-20): bit 0 local
power lost, bit 1 over-current, and the same bits for the changes. Port (tables
11-21, 11-22): state 0 connection, 1 enabled, 2 suspended, 3 over-current, 4 in
reset, 8 powered, 9 low speed, 10 high speed (neither: full); changes 0 connection,
1 enable, 2 suspend, 3 over-current, 4 reset. Clearing C_x acknowledges change x. The
speed means something only while the port is enabled.

**Too much current** (11.12.5): the hub switches the affected ports off. One that notices it for
all ports together switches all off, and says so only in its own status: neither the state nor the
change is set at a port. The host waits until the state is 0, powers the ports, and sets up anew
what is there.

**Status change endpoint** (11.12.4): a bitmap in whole bytes; bit 0 the hub, bit n port n.

**Beginning** (11.13, 11.23.1): at most 5 hubs are between the host and a device (4.1.1). The
status change endpoint works, and ports take power, once the hub is configured. Each port gets
SetPortFeature(POWER), and is good after `bPwrOn2PwrGood`. A reset by the hub lasts 10 to 20
ms, and then it sets C_RESET and the port is enabled (11.24.2.13, table 7-14).

**Translators** (11.14, 11.23.1): a hub at high speed translates for the low and full speed devices
behind it. `bDeviceProtocol` is 0 for a hub that runs at full speed, 1 with one translator, and 2
if it can also have one for each port. That one has an interface with protocol 1 in setting 0
and protocol 2 in setting 1, which SET_INTERFACE chooses while nothing is under way.

**ClearTTBuffer** (11.17.5, 11.24.2.3): after a control or bulk transfer through a translator has
failed, the host must have it forget the transaction, or it stays busy. `wValue`: bits 3..0 the
endpoint's number, 10..4 the device's address, 12..11 the endpoint's type (0 control), 15 the
direction. `wIndex` is the port if each has a translator, and else 1. It is no error if
nothing was buffered.

**C_ENABLE** (11.24.2.7.2.2) is set when an error at the port turned it off, and not when the host
did that. So a hub doesn't tell `usbd` of a port that the kernel turned off.

**Too much current** (11.12.5): the ports lose their power, and the host switches it on again once
the hub no longer reports that.

Times for `usbd`: 100 ms with a steady connection before the reset, 10 ms after it
(7.1.7.3, 7.1.7.5, table 7-14).

## 4. HID: descriptor, requests (HID 6.2.1, 7)

**HID descriptor** (6.2.1), type 0x21, in the configuration after its interface: `bcdHID[2]`
2, `bCountryCode` 4 (32 UK, 33 US, 0 not said), `bNumDescriptors` 5, then for each a type
and a length: `type[1] length[2]` at 6 + 3n. At least one, the report descriptor's.

HID is class 3. Subclass 1 has the boot protocol, and then protocol 1 is a
keyboard and 2 a mouse (4.2, 4.3, E.3).

| Request | Type | bRequest | wValue | wIndex | wLength |
|---|---|---|---|---|---|
| GET_DESCRIPTOR (7.1.1) | 81 | 6 | 0x2200 | interface | length |
| GET_REPORT (7.2.1) | A1 | 1 | kind << 8, report ID | interface | length |
| SET_REPORT (7.2.2) | 21 | 9 | the same | interface | length |
| SET_IDLE (7.2.4) | 21 | 0x0A | duration << 8, report ID | interface | 0 |
| GET_PROTOCOL (7.2.5) | A1 | 3 | 0 | interface | 1 |
| SET_PROTOCOL (7.2.6) | 21 | 0x0B | 0 boot, 1 report | interface | 0 |

Kinds: 1 input, 2 output, 3 feature. A duration is in units of 4 ms, and 0 means that
the device reports only when something changes. A host sets the protocol and doesn't
assume it (7.2.6).

## 5. Report descriptors (HID 5, 6.2.2, 8)

A list of items. An item's first byte: bits 1..0 the size of its data (0, 1, 2, and 3
for 4 bytes), bits 3..2 the type (0 main, 1 global, 2 local), bits 7..4 the tag. 0xFE
begins a long item: a byte of size, a byte of tag, then the data. None is defined
(6.2.2.3).

| Main (tag) | Global | Local |
|---|---|---|
| 8 Input | 0 Usage Page | 0 Usage |
| 9 Output | 1 Logical Minimum | 1 Usage Minimum |
| A Collection | 2 Logical Maximum | 2 Usage Maximum |
| B Feature | 3, 4 Physical Minimum, Maximum | 3 to 5 Designators |
| C End Collection | 5, 6 Unit Exponent, Unit | 7 to 9 Strings |
| | 7 Report Size, in bits | A Delimiter |
| | 8 Report ID | |
| | 9 Report Count | |
| | A Push, B Pop | |

- Input's bits: 0 constant, 1 variable (0 is an array), 2 relative (6.2.2.4).
- Globals stay until they are changed. Push and Pop save and restore all of them.
  Locals end with the next main item, whichever it is (6.2.2.8).
- A Usage of 1 or 2 bytes takes the Usage Page in force at the *main item*. One of 4 bytes
  has its page in its upper half, and a minimum of 4 bytes needs a maximum of 4
  (6.2.2.8).
- *Variable:* a field for each control, `Report Count` of them, each `Report Size` bits.
  Usages go to the controls in order, and the last one to all that are left.
- *Array:* each field holds the number of a control that is on. Logical Minimum is the
  first usage, and so on. A value out of range is no control (6.2.2.5).
- Fields are packed from bit 0 of the first byte, with no alignment (8.1). A field
  touches at most 4 bytes (8.4).
- If Logical Minimum and Maximum are both 0 or more, a value is unsigned, else it is two's
  complement (5.8). *Silent* on a maximum such as `25 FF` with a minimum of 0, which as a
  signed byte is -1. QEMU's keyboard has it, for 255. So: if the minimum isn't
  negative and the maximum is, the maximum is read as unsigned.
- A value out of the logical range is null: the control hasn't changed (5.10). `lib/usb` does so
  for movement. A key or button whose value is null counts as *up*, so that none stays
  down for a report that says nothing of it. One of a single bit, 0 to 1, has no null.
- If any Report ID is given, each report begins with a byte of ID, and one must be
  given before the first Input. ID 0 is reserved. One ID may come back later, and its
  fields go on where they stopped (6.2.2.7).
- Collections: 0 physical, 1 application, 2 logical; 0x80 and up are a vendor's, and
  main items in them are ignored (6.2.2.6), though their bits still count. The outermost
  must be an application collection (8.4), and its usage says what the device is.
- A main item without a usage is padding (6.2.2.9).
- Between a Delimiter (1) and a Delimiter (0) are other names for one control; the first is
  the preferred (6.2.2.8). They aren't allowed for application collections and arrays;
  `lib/usb` takes the first name there too.
- 6.2.2.6 also says to ignore a known collection with an unknown usage. `lib/usb` does so for
  the outermost only.

## 6. Usages (HUT)

- Pages: 1 generic desktop, 7 keyboard, 8 LEDs, 9 buttons, 0x0C consumer.
- Generic desktop (4): 1 pointer, 2 mouse, 4 joystick, 5 gamepad, 6 keyboard, 7 keypad;
  0x30 X, grows to the right; 0x31 Y, grows from far to near, so down a screen; 0x38
  wheel, grows when rolled forward, away from the user (4.2, 4.3).
- Buttons (12): 1 primary, 2 secondary, 3 tertiary. So 2 is the *right* button and 3
  the middle one, unlike `mouse(3)`. In an array 0 is no button.
- Consumer: media keys and AC Pan, 0x238. Not used here.
- Keyboard (10): 1 ErrorRollOver, 2 POSTFail, 3 ErrorUndefined are states, not keys. Letters
  04 to 1D, 1 to 9 and 0 at 1E to 27, Enter 28, Escape 29, Backspace 2A, Tab 2B, Space 2C, then
  `- = [ ]` 2D to 30, `\` 31, Non-US # 32, `; ' `` ` `` , . /` 33 to 38, Caps Lock 39, F1 to
  F12 3A to 45, PrintScreen 46, Scroll Lock 47, Pause 48, Insert 49, Home 4A, PageUp 4B, Delete
  4C, End 4D, PageDown 4E, Right 4F, Left 50, Down 51, Up 52, Num Lock 53, keypad `/ * - +` 54 to
  57, Enter 58, 1 to 9 59 to 61, 0 62, `.` 63, Non-US \ 64, Application 65, keypad `=` 67, F13 to
  F24 68 to 73. E0 to E7: left Ctrl, Shift, Alt, GUI, then the right ones. E8 up reserved.
- Notes 5 and 9 of the table: on a UK keyboard 32 has `#` and `~`, and 64, beside the left
  Shift, has `\` and `|`. On a US one 32 is `\` and `|`.

## 7. The boot protocol (HID appendices B, C, F)

- Keyboard, 8 bytes: modifiers (bit n is usage E0 + n), one reserved byte to ignore, six
  usages of keys that are down, 0 for none. The order means nothing.
- Mouse, 3 bytes or more: buttons 1 to 3 in bits 0 to 2, X, Y, each a signed byte,
  relative. More bytes are the device's own; so is the wheel.
- Too many keys: ErrorRollOver in all key fields. The modifiers are still right (C).
- A host compares each report with the last. Keys that change in one report have no order (C).
- Repeating, and the lights of the locks, are the host's work (C).

## 8. The examples used as tests

- E.1 to E.10: a keyboard with a mouse, two interfaces, all bytes given. Its configuration is
  0x3B bytes, the report descriptors 0x3F and 0x32.
- B.1 and B.2: the same reports, with a keyboard's array to 255.
- 8.3: Alt, Ctrl, Del. C: rollover. 8.5: report ID 0x0A. D.1: Push and Pop, a joystick.

## 9. Key maps

US characters are those that HUT names. UK, where it differs, from Microsoft's reference:

| Usage | Key | Plain | Shift | AltGr | Shift AltGr |
|---|---|---|---|---|---|
| 1F | 2 | `2` | `"` | | |
| 20 | 3 | `3` | `£` | | |
| 21 | 4 | `4` | `$` | `€` | |
| 34 | right of ; | `'` | `@` | | |
| 35 | left of 1 | `` ` `` | `¬` | `¦` | |
| 32, 31 | beside Enter | `#` | `~` | `\` | `\|` |
| 64 | beside left Shift | `\` | `\|` | | |
| 04 08 0C 12 18 | a e i o u | | | `á é í ó ú` | `Á É Í Ó Ú` |

- Both 31 and 32 are scan code 2B on a PC, so a map gives both the same characters. On
  the US map 31, 32 and 64 are all `\` and `|`.
- Caps Lock swaps the cases of letters, those of AltGr among them, and touches nothing else.
- Ctrl: letters give 1 to 1A; `[` 1B, `\` 1C, `]` 1D, `^` 1E, `_` 1F, `@` 0. On the UK map the key
  with `#` gives 1C too, as in Microsoft's table. Digits and other signs
  give nothing.
- The keypad gives digits with Num Lock, and without it what HUT names beside them; 5 then has
  nothing. Silent on how Num Lock starts: `lib/usb` starts with it on.
- keyboard(6): Enter is a newline, 0x0A; Delete is 0x7F. It names 0x80, "view", for the down
  arrow of some machines, and no value for any other key. So the arrows, function keys and the
  rest are names in `lib/usb`, not runes.

## 10. What QEMU's devices send

Read from QEMU 10.2.1 through its UHCI controller at full speed. These are tests too.

- **usb-kbd**, 0627:0001, a boot keyboard. Its report descriptor is B.1 with `25 FF` and `29 FF`.
  The same report may come twice. The monitor's `sendkey less` sends usage 64, and
  `sendkey backslash` 31, so on the UK map they type `\` and `#`.
- **usb-mouse**, a boot mouse, `bcdHID` 0x0001: 5 buttons, X, Y and wheel, 4 bytes.
- **usb-tablet**, no boot protocol: 5 buttons, X and Y absolute, 16 bits, 0 to 0x7FFF, and a
  relative wheel, in a *mouse* collection.
- **usb-hub** runs at full speed only, and sets C_ENABLE too when a reset ends. It has 8
  ports, a descriptor of 10 bytes. By table 11-13 it would be 11: the second byte of
  `PortPwrCtrlMask` is missing. So that field isn't asked for.
