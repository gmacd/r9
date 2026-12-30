# BCM2712 HDMI sound: reference sheet

What M14's sound driver is written from: how to send PCM over HDMI on the
Pi 500+ (BCM2712, D0 silicon). Facts only, in our own words. The rules on
sources are in `../milestones/M11.md`: the driver's writer works from this sheet
and does not open the source.

Written 2026-12-28. **Nothing here has been tried on the board** unless it says
[board].

Marks:

| Mark | Source |
|---|---|
| [public] | a published document, named beside it (list at the end) |
| [dtb] | `aarch64/lib/bcm2712-rpi-500.dtb` |
| [board] | measured by r9 before, see `bcm2712-display.md` |
| [linux] | the Raspberry Pi kernel, branch rpi-6.12.y, 6.12.123, commit 73f9ff1d14b6. The letter says which file (below) |
| [derived] | worked out here from the others |
| [unverified] | not settled by any source or trial |

Linux files: **H** `drivers/gpu/drm/vc4/vc4_hdmi.c`, **R** `vc4_hdmi_regs.h`,
**B** `vc4_regs.h`, **P** `vc4_hdmi_phy.c`, **S** `vc4_hvs.c` (all in that
directory), **D** `drivers/dma/bcm2835-dma.c`, **V**
`drivers/clk/bcm/clk-bcm2711-dvp.c`, **C** `drivers/clk/bcm/clk-raspberrypi.c`,
**T** the `arch/arm64/boot/dts/broadcom` trees. In mainline 6.18, R's offsets and
B's audio bits are the same, but D has no BCM2712 support.

Registers are 32 bits, little-endian. Offsets are in bytes. Register names are
ours. "W1C" means that writing 1 clears the bit.

## 0. In short

- The samples go: memory, DMA channel, audio FIFO, HDMI core, audio sample
  packets. The CPU writes each sample as a 32-bit IEC 60958 subframe, with
  preamble, channel status and parity made by software.
- Use DMA: controller `dma40`, a channel from 6 to 10, request line 12 for HDMI0
  and 13 for HDMI1.
- No clock has to be set up if the firmware shows a picture, except that the
  108 MHz audio clock's gate must be open. Check it; the firmware may leave it
  closed.
- Sound needs the link in HDMI mode, not DVI. One bit tells.
- Reading an HDMI register while the HDMI core's clock is off **stalls the CPU
  without an error**. Ask the firmware for the clock first (section 3).

## 1. Register blocks

The tree gives addresses on the `soc` bus; add 0x10_0000_0000 for the CPU's
address [dtb]. Both HDMI nodes are marked `disabled`, though the firmware uses
the hardware, as with the pixel valves [dtb].

| | HDMI0 | HDMI1 |
|---|---|---|
| Node | `/soc@107c000000/hdmi@7c701400` | `/soc@107c000000/hdmi@7c706400` |
| Compatible | `brcm,bcm2712-hdmi0` | `brcm,bcm2712-hdmi1` |

| `reg` index | `reg-names` | HDMI0 | HDMI1 | Size | For audio |
|---|---|---|---|---|---|
| 0 | `hdmi` | 0x10_7c70_1400 | 0x10_7c70_6400 | 0x300 | **yes**: the HDMI core |
| 1 | `dvp` | 0x10_7c70_1000 | 0x10_7c70_6000 | 0x200 | no |
| 2 | `phy` | 0x10_7c70_1d00 | 0x10_7c70_6d00 | 0x300 | read only, for the pixel clock |
| 3 | `rm` | 0x10_7c70_2000 | 0x10_7c70_7000 | 0x80 | read only, for the pixel clock |
| 4 | `packet` | 0x10_7c70_3800 | 0x10_7c70_8800 | 0x200 | **yes**: packet memory |
| 5 | `metadata` | 0x10_7c70_4000 | 0x10_7c70_9000 | 0x800 | no |
| 6 | `csc` | 0x10_7c70_0100 | 0x10_7c70_0180 | 0x80 | no |
| 7 | `cec` | 0x10_7d51_0800 | 0x10_7d51_1000 | 0x100 | no |
| 8 | `hd` | 0x10_7c72_0000 | **the same** | 0x100 | **yes**: the audio FIFO |

All [dtb]. The blocks aren't page-aligned, and several share a page. The `hd`
block is one block for both ports, with a set of registers for each.

One more block, `brcm,brcm2711-dvp` (`/soc@107c000000/clock@7c700000`), at
0x10_7c70_0000, size 0x10 [dtb]:

| Offset | Name | Bits |
|---|---|---|
| 0x04 | Resets | bit 1 HDMI0, bit 2 HDMI1; 1 holds it in reset. **Never write it**: a pulse loses the picture [linux V, T; the effect is derived] |
| 0x08 | Clock gates | bit 3 HDMI0's 108 MHz audio clock, bit 4 HDMI1's; **1 is stopped**, 0 is running [linux V] |

### Core registers (block `hdmi`), the same offsets in both ports [linux R]

| Offset | Name | Section |
|---|---|---|
| 0x07c | Video FIFO control | 2 |
| 0x0a4 | Audio channel map | 4 |
| 0x0a8 | Audio bus configuration | 4 |
| 0x0c0 | Audio packet configuration | 4 |
| 0x0c4 | Packet memory configuration | 5 |
| 0x0cc | Packet memory status | 5 |
| 0x0d0 | Clock regeneration configuration (N) | 3 |
| 0x0d4 | CTS, first | 3 |
| 0x0d8 | CTS, second | 3 |
| 0x0e8 | Scheduler control (HDMI or DVI) | 2 |
| 0x0ec, 0x0f0 | Horizontal timings | 3 |
| 0x0f4, 0x0f8, 0x100, 0x104 | Vertical timings | 3 |
| 0x194, 0x198 | General control packet: configuration, word 1 | 2 |
| 0x1c8 | Hot plug: bit 0 is 1 with a display connected [linux B] | 1 |
| 0x1e4 | Scrambler: bit 0 is on, for rates above 340 MHz only [linux H] | |

### FIFO registers (block `hd`) [linux R]

| Name | HDMI0 | HDMI1 |
|---|---|---|
| FIFO control | 0x10 | 0x30 |
| FIFO thresholds | 0x14 | 0x34 |
| FIFO format | 0x18 | 0x38 |
| **FIFO data** | 0x1c | 0x3c |
| Sample clock divider | 0x20 | 0x40 |
| Video control | 0x44 | 0x48 |
| Frame count | 0x60 | 0x64 |

So the data register is at **0x10_7c72_001c** for HDMI0 and **0x10_7c72_003c** for
HDMI1.

### Which port the firmware uses

- r9's display driver already knows it: scaler channel 0 and pixel valve 0 feed
  HDMI0, 1 feed HDMI1 [board]. Use the channel that it found.
- Confirm with bit 31 (video on) of the port's video control [linux B], and bit 0
  of hot plug. The frame count should rise from one read to the next
  [unverified].
- Channel 1 runs at 640x480 with nothing plugged in [board], so "running" alone
  is not enough to choose HDMI1. Touch only the port that shows the screen.

## 2. HDMI or DVI

Scheduler control, offset 0x0e8 [linux B, H]:

| Bit | Meaning |
|---|---|
| 0 | the mode asked for: 1 HDMI, 0 DVI |
| 1 | the mode in effect, read only: 1 HDMI |
| 3 | always keep packets out of the vertical blanking's guarded part [the reading of its name is unverified]; leave |
| 5 | ignore vertical sync predictions; Linux sets it |
| 15 | the format is set by hand; Linux sets it |

**The link carries sound only if bits 0 and 1 are both 1.** A DVI link has no
packets [public: HDMI 1.4b, 5.1 and appendix C].

### Will the firmware choose HDMI?

- `hdmi_drive=2` in `config.txt` is documented as "HDMI, with sound", and `1` as
  DVI; `hdmi_drive:1=2` addresses HDMI1 [public: legacy config.txt]. The page
  describes the older firmware display driver. **Whether the Pi 5's firmware
  obeys it is unverified.** It costs one line in `config.txt` to try.
- `hdmi_force_edid_audio=1` is on the same page, as doubtful, and concerns the
  firmware's own audio driver. Not needed.
- Firmware normally reads the display's EDID and picks a mode [public:
  config.txt, `disable_fw_kms_setup`]. An EDID with HDMI's vendor block (OUI
  00-0c-03) says the display takes HDMI [public: HDMI 1.4b, 8.3.2].
- Circle, a bare-metal library, claims HDMI sound without the firmware's audio
  service on the Pi 5 [public: its README's table]. So it works without
  Linux, but the README doesn't say who chose the mode. Its source was not opened.
- **Likely, unverified:** with a monitor or television on a real HDMI input, the
  firmware leaves HDMI mode on. With a DVI monitor or no EDID it leaves DVI. Stage
  A settles it by one read.

### Changing DVI to HDMI ourselves

Only if stage A finds DVI and `hdmi_drive=2` doesn't change it. Steps
[linux H], values [derived] where marked:

1. Packet memory configuration (0x0c4): set bit 16, keep the rest.
2. Scheduler control: set bit 0, keep the rest.
3. Wait until its bit 1 is 1; allow 1 second.
4. Send an AVI infoframe. HDMI needs one from a source that does more than plain
   RGB video [public: HDMI 1.4b, 8.2.1]. If packet 2 is already on (section 5),
   leave it. Otherwise, for 1920x1080 at 60 Hz, full-range RGB, 16:9, CEA mode 16,
   at packet memory offset 0x48 [derived from CEA-861; the layout is in section 5]:
   0x000d_0282, 0x0828_101f, 0x0000_0010, then six words of 0.
5. General control packet: in word 1 (0x198) bits 7:0 are 0x10, "clear mute"
   (0x01 would be "set mute"), and bits 15:8 the colour depth, 0 for 8 bits. Then
   set bit 31 of 0x194, which sends it.
6. Recentre the video FIFO. Read 0x07c and keep only the bits in 0xefff. Write it
   with bit 6 clear, then with bit 6 set. Wait 1 ms. Write both again. Bit 14
   becomes 1 when it is done; allow 1 ms or more.

The screen can go dark for a second as the monitor locks again [unverified]. If
step 3 fails, clear bit 0 again. To go back to DVI: clear bit 0 and wait for bit 1
to be 0.

## 3. Clocks

### Is it safe to touch the registers?

If the firmware started with no display connected, the HDMI core's clock can be
at rate 0, and **a register access then stalls the CPU silently**
[linux H, C]. No abort comes, so r9 can't catch it; the watchdog resets the board
after 15 s. Before the first access, ask by mailbox. The tags are [public:
mailbox wiki]; the numbers of the last two clocks are [linux, H's node with the
firmware clock header `include/soc/bcm2835/raspberrypi-firmware.h`]:

| Clock | Number |
|---|---|
| Pixel | 9 |
| **HDMI core** (`hdmi` in the node, 0xd in its `clocks`) | 13 |
| Pixel path (`bvb`, 0xe) | 14 |

| Tag | Request value | Answer |
|---|---|---|
| 0x0003_0001 get state | clock number; 8-byte buffer | number, state: bit 0 on, bit 1 "no such clock" |
| 0x0003_0002 get rate | same | number, rate in Hz |
| 0x0003_0047 get measured rate | same | number, rate in Hz |

Go on only if clock 13 is on and its rate isn't 0. Linux keeps it at 120 MHz or more [linux C] and at least 1% above the TMDS rate [linux H]. An
unanswered tag means "don't know": then rely on r9 having found the running scaler
channel and a display's framebuffer, with the watchdog as the net.

After a cold start clock 13 may be on with a rate of 0 Hz, though there is a picture (S-65, seen on the board).
Then set it: tag 0x0003_8002, whose value is 12 bytes, the clock's number, the rate in Hz, and a word that matters
only for the CPUs' clock (0: the firmware also raises voltage and memory for a faster one; 1: it doesn't). The answer
has 8 bytes, the number and the rate that it took, which may be another. Measure it after that. Don't lower a clock that runs.

### Audio clock

A fixed 108 MHz clock, `/clk-108M` [dtb], through the gate in section 1. Clear the
port's gate bit before starting: read 0x10_7c70_0008, clear bit 3 (HDMI0) or bit 4
(HDMI1), write. Keep the other bits.

### Power

The HDMI nodes name no power domain [dtb], and Linux switches none for them on
this chip. The PHY needs nothing for audio either: older chips have a random
number generator there to switch on for audio, but Linux does not do so on the
BCM2712 [linux H].

### The TMDS clock

What must be known is the TMDS character rate, which for 8 bits a colour is
the pixel clock. Four ways, to check against each other:

1. Mailbox clock 9, measured rate. [unverified that it is this port's]
2. **From the timings and the frame rate.** r9 measured 16,666 us a frame [board].
   Totals from the core's registers [linux H]:

   | Offset | Bits |
   |---|---|
   | 0x0ec | 13:0 active width, 14 and 15 sync polarity, 28:16 front porch |
   | 0x0f0 | 10:0 sync width, 26:16 back porch |
   | 0x0f4 | 12:0 active height, 22:16 front porch, 28:24 sync lines |
   | 0x104 | 8:0 back porch |

   The width total is the sum of its four, and so is the height. 1080p is 2200 x 1125
   [public: CEA-861], x 60 Hz = 148.5 MHz. [derived]
3. From the PLL, as Linux sets it [linux P; the inverse is derived]:
   rate = 54,000,000 x O / (2^21 x d x 10), where O is bits 30:0 of `rm` offset 0x18
   and d is bits 9:0 of `phy` offset 0x2c. For 148.5 MHz Linux would have
   O = 0x1810_0000, d = 7. The firmware may use another divider; other values with
   the same result are fine. [unverified for the firmware's settings]
4. The mode is CEA 16, so 148.5 MHz.

Note 59.94 Hz modes, whose clocks are 1000/1001 of these.

### N and CTS

128 x fs = TMDS x N / CTS, so **CTS = TMDS x N / (128 x fs)**. N should be 128 x fs /
1000, which is **6144 at 48 kHz**, and then CTS = TMDS / 1000 [public: HDMI 1.4b,
7.2].

| TMDS clock | N | CTS at 48 kHz |
|---|---|---|
| 25.2 MHz | 6144 | 25200 |
| 27 MHz | 6144 | 27000 |
| 65 MHz | 6144 | 65000 |
| 74.25 MHz | 6144 | 74250 |
| 108 MHz | 6144 | 108000 |
| **148.5 MHz** | 6144 | **148500** |
| 154 MHz | 6144 | 154000 |
| 241.5 MHz | 6144 | 241500 |
| 297 MHz | 6144 | 297000 |
| 594 MHz | 6144 | 594000 |
| 25.2 / 1.001 | 6864 | 28125 |
| 74.25 / 1.001 | 11648 | 140625 |
| 148.5 / 1.001 | 5824 | 140625 |

The last three are the standard's exact pairs [public: HDMI 1.4b, 7.2.3], but see
the note on bit 24.

Clock regeneration configuration, 0x0d0 [linux B]:

| Bits | Meaning |
|---|---|
| 19:0 | N |
| 24 | the hardware works out CTS from N and the two clocks. N must then be a multiple of 128 |
| 25 | send no clock regeneration packets |
| 26 | count CTS periods by the audio bus and not by the pixel clock |

**Write 0x0100_1800**: bit 24 and N = 6144. 6144 is a multiple of 128 and works for
every rate above, also the 1.001 ones, since the hardware measures CTS. (5824
isn't a multiple of 128.) Linux writes CTS to 0x0d4 and 0x0d8 too, the same value
in both. They are for when bit 24 is 0, and the two then take turns. Do the
same; an approximate value does no harm with bit 24 set [linux H, B; the last is
derived].

### Sample clock divider (0x20 / 0x40)

Sample rate = audio clock x (M + 1) / N', with N' in bits 31:8 and M in bits 7:0
[linux B, H].

| Rate | N' | M | Value |
|---|---|---|---|
| **48 kHz** | 2250 | 0 | **0x0008_ca00** |
| 44.1 kHz | 120000 | 48 | 0x01d4_c030 |

[derived]. 108 MHz and the pixel clock should come from one 54 MHz crystal, so they
would not drift [unverified]. If the pitch is wrong, this is the register to suspect.

## 4. The audio path

### FIFO control (0x10 / 0x30) [linux B]

| Bit | Meaning |
|---|---|
| 0 | reset, a single shot; reads as anything |
| 1 | error: overflow. W1C |
| 2 | error: underflow. W1C |
| 3 | on |
| 7:4 | number of channels: 2 |
| 8 | the hardware makes the parity bit (31) of each word; 0 passes ours through |
| 9 | flush the FIFO |
| 10 | read only: empty |
| 11 | read only: full |
| 12 | take whole samples only. Linux sets it |
| 13 | keep channels aligned. Linux sets it |
| 14 | read only: busy |
| 15 | late: data came slower than the sample rate and the FIFO ran dry. W1C |

| Value | Use |
|---|---|
| 0x8207 | reset, flush and clear the three errors |
| 0x3028 | run, 2 channels, parity from software. What Linux uses |
| 0x3128 | the same with parity from the hardware [unverified] |

As the errors are W1C, a read-modify-write clears them. Write whole values.

### Thresholds (0x14 / 0x34) [linux B, H]

**The layout differs between silicon revisions.** The Pi 500+ is D0: register 0 of
the scaler reads 0x2454 [board], and its low byte is 0x54 on D0 and 0x53 on C
[linux S, B].

| Field | D0 bits | C bits | Linux's value |
|---|---|---|---|
| Panic, high | 29:23 | 29:24 | 0x10 |
| Panic, low | 21:15 | 21:16 | 0x10 |
| Request, high | 13:7 | 13:8 | 0x1c |
| Request, low | 6:0 | 5:0 | 0x1c |

**D0: 0x0808_0e1c.** C: 0x1010_1c1c.

Presumably in words: the FIFO asks for data (DREQ) below 28 and raises the bus
priority (panic) below 16 [unverified]. 28 words are 291 us at 48 kHz stereo.

### Format (0x18 / 0x38) [linux B, H]

Bits 23:16 the coding, 2 for PCM (200 is high bit rate). Bits 15:8 the sample
rate: 7 is 32 kHz, 8 is 44.1, **9 is 48**, 11 is 88.2, 12 is 96, 14 is 176.4, 15
is 192. **PCM at 48 kHz: 0x0002_0900.** It is a header sent ahead of the data;
Linux's register notes doubt that it has an effect.

### Audio bus configuration (0x0a8) [linux B, H]

| Bits | Meaning | Value |
|---|---|---|
| 15:0 | a bit for each channel in use | 3 |
| 26 | reverse the bits | 1 |
| 27 | reverse the format word | 1 |

**0x0c00_0003.** The bit names suggest that they undo the bus's bit order. With
both set, the words are laid out as below.

### Channel map (0x0a4) [linux H]

Four bits for each channel from bit 0: which HDMI channel it goes to. Left to 0 and
right to 1: **0x0000_0010**. (Older chips use three bits.)

### Audio packet configuration (0x0c0) [linux B, H]

| Bits | Meaning | Value |
|---|---|---|
| 7:0 | a bit for each channel in use | 3 |
| 8 | bit 9 decides the layout, not bits 7:0 | 0 |
| 9 | layout: 1 is more than 2 channels | 0 |
| 13:10 | the preamble value that starts a block | 8 |
| 18 | force the block start | 0 |
| 19 | force "sample present" | 0 |
| 24 | send zeros in channels not in use | 1 |
| 29 | send zeros when a sample is marked flat | 1 |

**0x2100_2003.** Bits 13:10 must match the preamble that our words use.

### The words

One 32-bit word for each channel of each frame: left, right, left, right. **Software makes
all of it**: Linux gives the hardware ready IEC 60958 subframes [linux H], which
user space builds. The word is little-endian [linux H]:

| Bits | Contents |
|---|---|
| 3:0 | preamble code, see below |
| 7:4 | 0 |
| 27:4 | the sample, 24 bits, signed. **A 16-bit sample is in 27:12**, and 11:4 are 0 |
| 28 | validity: 0 is good PCM |
| 29 | user data: 0 |
| 30 | channel status: one bit of a 192-bit block |
| 31 | parity: makes the number of ones in bits 31:4 even |

The time slots are [public: IEC 60958-1]. The preamble codes are the ones that
Linux's players use with this hardware, from alsa-lib's documented defaults; only 8
is confirmed by the kernel [linux H]:

| Code | When |
|---|---|
| 8 | left, first frame of a block (B, or Z) |
| 2 | left, the other frames (M, or X) |
| 4 | right, always (W, or Y) |

**A block is 192 frames.** Frame i of the block carries bit i of the channel status
in bit 30 of both words. The channel status, consumer PCM at 48 kHz, 16 bits
[public: IEC 60958-3; the choice of values follows Linux's players]:

| Byte | Value | Meaning |
|---|---|---|
| 0 | 0x04 | consumer, PCM, no copyright claimed |
| 1 | 0x82 | category: PCM coder, original |
| 2 | 0x00 | source and channel not given |
| 3 | 0x02 | 48 kHz |
| 4 | 0x02 | 16-bit samples |
| 5 to 23 | 0 | |

So bit 30 is 1 in frames **2, 9, 15, 25 and 33** of each block, and 0 in the rest.

Making a word from sample `s`, as 16 bits: shift it up by 12; set bit 30 if the frame is
one of the five; set bit 31 if the number of ones so far is odd; then add the preamble
code, which isn't counted.

Test values [derived], with frames counted in the block:

| Sample | Channel | Frame | Word |
|---|---|---|---|
| 0 | left | 0 | 0x0000_0008 |
| 0 | right | 0 | 0x0000_0004 |
| 0 | left | 1 | 0x0000_0002 |
| 0 | left | 2 | 0xc000_0002 |
| 0 | right | 2 | 0xc000_0004 |
| 1 | left | 0 | 0x8000_1008 |
| 1 | right | 2 | 0x4000_1004 |
| 0x1234 | left | 0 | 0x8123_4008 |
| -1 | right | 0 | 0x0fff_f004 |
| -32768 | left | 5 | 0x8800_0002 |

**The block must stay unbroken.** So a ring that is played again and again must hold
a multiple of 192 frames (1536 bytes), and a refill must go on from the frame the
place in the ring stands for.

## 5. Packet memory and the audio infoframe

Packet memory configuration (0x0c4) and status (0x0cc) [linux B, H]:

| Bits | Configuration | Status |
|---|---|---|
| 7:0 (at least) | send packet n | packet n is being sent |
| 16 | the packet memory is on. It must be on before writing to it | |

Packet n is infoframe type 0x80 + n: 1 vendor, 2 AVI, 3 source, **4 audio**, 7 HDR.
It is at n x 0x24 in the `packet` block [linux H]. The audio packet is thus at
offset **0x90**: 0x10_7c70_3890 for HDMI0 and 0x10_7c70_8890 for HDMI1.

Its nine words hold the packet's 31 bytes, 3 and 4 in turn [linux H]:

| Word | Bits 7:0 | 15:8 | 23:16 | 31:24 |
|---|---|---|---|---|
| 0 | type | version | length | 0 |
| 1 | checksum | byte 1 | byte 2 | byte 3 |
| 2 | byte 4 | byte 5 | byte 6 | 0 |
| 3 | byte 7 | byte 8 | byte 9 | byte 10 |
| 4 to 8 | the same way on: three bytes, four, three, four, three | | | |

The audio infoframe [public: CEA-861, HDMI 1.4b 8.2.2]:

| Byte | Value | Meaning |
|---|---|---|
| type | 0x84 | |
| version | 1 | |
| length | 10 | |
| checksum | **0x70** | all bytes from the type to the last add up to 0, modulo 256 |
| 1 | 0x01 | bits 2:0 channels less one; 7:4 coding, 0 "see the stream" |
| 2 | 0 | rate and size, 0 "see the stream"; HDMI wants 0 |
| 3 | 0 | |
| 4 | 0 | speakers: front left and right |
| 5 | 0 | no level shift, down-mix allowed |
| 6 to 10 | 0 | |

**The words: 0x000a_0184, 0x0000_0170, and seven of 0** [derived].

To send or change it [linux H]:

1. See that bit 16 of the configuration is set. If not, set it.
2. Clear bit 4 of the configuration, keeping the others: the firmware's AVI
   packet is probably bit 2.
3. Wait until bit 4 of the status is 0; allow 100 ms.
4. Write all nine words. Old bytes left behind are sent, and analysers
   complain.
5. Set bit 4 of the configuration, keeping the others.
6. Wait until bit 4 of the status is 1; allow 100 ms.

To stop it, do steps 2 and 3.

## 6. DMA

### Controller and channels [dtb]

| Node | Registers | Channels | Mask for the Arm |
|---|---|---|---|
| `/axi/dma@10000` (`dma32`) | 0x10_0001_0000, 0x600 | 0 to 5 | 0x3f |
| `/axi/dma@10600` (`dma40`) | 0x10_0001_0600, 0x600 | 6 to 11 | **0x7c0: 6 to 10** |

Both are `brcm,bcm2712-dma`. The mask counts channels from 0, not from the
node's first. Channel 11 belongs to the firmware [linux T]. Channel n is at
0x10_0001_0000 + 0x100 x n.

| Channel | Registers | SPI | INTID |
|---|---|---|---|
| 6 | 0x10_0001_0600 | 0x56 (86) | 118 |
| 7 | 0x10_0001_0700 | 0x57 (87) | 119 |
| 8 | 0x10_0001_0800 | 0x58 (88) | 120 |
| 9 | 0x10_0001_0900 | 0x59 (89) | 121 |
| 10 | 0x10_0001_0a00 | 0x5a (90) | 122 |

Each has its own level interrupt, active high, named `dma6` and so on.

Use `dma40`: both HDMI nodes ask for it. Its channels are of the kind that the
BCM2711 datasheet calls DMA4, documented in its chapter 4 [public]; Linux treats
them the same [linux D]. What follows is [public: BCM2711, 4] unless marked,
and assumed the same on the BCM2712.

### Request lines [dtb]

The one cell of `dmas` is 0x41fa_000c for HDMI0 and 0x41fa_000d for HDMI1. Bits 4:0
are the request line: **12 for HDMI0, 13 for HDMI1**. (C silicon has 10 and 17
[linux T], so read them from the tree.) The rest are wishes [linux D]:

| Bits | Value | Wish |
|---|---|---|
| 19:16 | 10 | normal bus priority |
| 23:20 | 15 | bus priority in a panic |
| 24 | 1 | read memory 128 bits at a time |
| 30 | 1 | bursts of 4 |

### Channel registers

| Offset | Name |
|---|---|
| 0x00 | Control and status |
| 0x04 | Address of the current control block, shifted right by 5 |
| 0x0c | Debug |
| 0x10 | Transfer information |
| 0x14, 0x18 | Source: address bits 31:0; information, with address bits 39:32 |
| 0x1c, 0x20 | Destination: the same |
| 0x24 | Length left, in bytes |
| 0x28 | Next control block, shifted right by 5 |
| 0x2c | Debug 2: 8:0 writes and 24:16 reads still out |

Only control, control block address and debug are for writing; the hardware loads the
rest from the control block.

**Control and status:**

| Bits | Meaning |
|---|---|
| 0 | active. Clearing it pauses at a safe point, setting it goes on. Clears itself at the end of the chain |
| 1 | a block ended. W1C |
| 2 | interrupt. W1C |
| 3 | the request line is asking |
| 4, 5 | reading, writing paused |
| 6 | waiting for the request line. Normal while the FIFO is full |
| 7 | waiting for writes to be answered |
| 9:8 | reserved in the datasheet; Linux always sets both, for privileged access [linux D] |
| 10 | error; see debug |
| 19:16 | priority |
| 23:20 | panic priority |
| 24 | busy |
| 25 | transfers still out |
| 28 | wait for all writes before ending a block |
| 29 | ignore the debugger's pause |
| 30 | abort this block and go to the next |
| 31 | halt: finish cleanly and go idle |

**Debug:**

| Bits | Meaning |
|---|---|
| 0, 1, 2, 3 | error: write, FIFO, read, reading a control block. Reading clears them |
| 8 | interrupt on error |
| 9 | abort on error; 1 after reset |
| 10 | halt on error |
| 17:14, 21:18 | state of the reader, of the writer |
| 23 | reset the channel. Fatal with transfers still out |

### Control block

Eight words, aligned to 32 bytes:

| Word | Contents | HDMI0 | HDMI1 |
|---|---|---|---|
| 0 | transfer information, no interrupt | 0x9804 | 0x9a04 |
| 0 | the same, with an interrupt at its end | **0x9805** | **0x9a05** |
| 1 | source address 31:0 | buffer | buffer |
| 2 | source information | 0x5300 + address bits 39:32 | same |
| 3 | destination address 31:0 | 0x7c72_001c | 0x7c72_003c |
| 4 | destination information | **0x0310** | 0x0310 |
| 5 | length in bytes, less than 2^30, not 0 | | |
| 6 | next block's address, shifted right by 5; 0 ends | | |
| 7 | 0 | | |

The values are [derived] from Linux's choices [linux D] and these fields:

- Transfer information: 0 interrupt at the end; 1 two-dimensional; 2 wait for each
  write's answer (Linux sets it); 3 wait for each read's; 13:9 request line; 14 the
  request line paces reads; 15 it paces writes; 23:16 and 31:24 extra wait
  cycles for reads and writes.
- Source and destination information: 7:0 address bits 39:32; 11:8 burst length
  less one (0 is a single transfer, 3 is four [linux D]); 12 address increments; 14:13 width, 0 for 32 bits, 2
  for 128; 15 don't access at all; 31:16 stride.

So: read memory in bursts of four 128-bit pieces, write bursts of four 32-bit words
to the fixed data register, paced by the request line. If bursts to the FIFO
misbehave, try single writes: 0x0010 in word 4.

Align buffers to 16 bytes at least, and to a cache line if anything maps them
cached. Keep a buffer from crossing 4 GiB, so that its position is one register.

### Addresses and caches

- `/axi` has `dma-ranges` that map each address to itself: 0 to
  0xf_ffff_ffff, and 0x10_0000_0000 to 0x10_ffff_ffff among others [dtb]. So the
  controller uses **the CPU's physical addresses**, for memory and for the data
  register. No 0xc000_0000 alias and no 0x7e00_0000 bus address.
- A control block must be below 128 GiB, as its shifted address has 32 bits.
- Neither the node nor `/axi` says `dma-coherent` [dtb]: **the controller doesn't
  see the caches**. Map blocks and buffers uncached, and use `dsb` before starting
  the channel or going on with it. Or clean the cache to memory.

### A ring

Make one control block for each period, each with its interrupt bit set, the last one's
next block being the first. It then runs until it is stopped [linux D].

Suggested [derived]: 4 periods of 384 frames. A frame is 8 bytes, so a period is 3072
bytes and 8 ms, two channel status blocks; the ring is 12288 bytes and 32 ms.

Start [linux D]: see that the control block address reads 0 and that active is 0; write
the first block's address, shifted right by 5, to 0x04; write **0x00fa_0301** to 0x00
(active, 9:8, priority 10, panic 15).

**Interrupt**: write **0x00fa_0305** to 0x00: it clears the interrupt and leaves the
channel active [linux D]. Since bits 1 and 2 are W1C and active is in the same
register, never write a value without active here unless a pause is meant. A stop in
progress on another core must exclude the handler.

**Position**: read the source address, 0x14. It moves on during a block and is the address *being
read*, so what is heard is behind it by what the channel and the FIFO hold: up to
about 200 words, 2 ms [derived, depth unverified]. Write new sound at least a period ahead of it.

**Pause**: clear active; set it to go on. The FIFO runs dry in the meantime, so
this isn't a way to pause sound. Play zeros instead.

**Stop** [linux D]:

1. If the control block address is 0, it is already idle.
2. Write control with active clear.
3. Wait until bit 25 is 0, with a limit. It can stay set if the FIFO never takes
   the data, for example with the audio clock stopped.
4. Write 0x0000_0300 to control.
5. Read debug, set bit 23, write it back. The datasheet calls this fatal
   with transfers still out; Linux does it after its limit all the same.
6. See that the control block address reads 0.

**Errors**: look at bit 10 in the interrupt handler, then read debug, which clears it. By
default an error aborts the block and goes to the next, silently. Set debug bit 8 to
be told.

The BCM2711 also has a status register for all channels at 0xfe0 and an
enable register at 0xff0. The BCM2712's nodes don't cover them, and Linux doesn't use them. Leave them alone.

### Feeding the FIFO by the CPU

48 kHz stereo is **96,000 words a second**, one each 10.4 us.

- Depth: no source says. The threshold fields are 7 bits on D0 and 6 on C, so
  perhaps 128 and 64 words [unverified]: 1.33 ms or 0.67 ms of sound.
- Bits: "full" and "empty" in FIFO control, so the loop is: while not full, write a
  word to the data register.
- Interrupt: none for the FIFO is in the tree [dtb]. The HDMI nodes' five are for
  CEC and hot plug, behind `/soc@107c000000/interrupt-controller@7d510600`.
- r9's tick is 120 Hz, 8.3 ms or 800 words. The tick can't feed it. A timer at 2 kHz
  could, just, if nothing holds interrupts off for 0.5 ms. Or a core that does
  nothing else.

**So: the CPU for a first tone, as a test with fewer unknowns, and DMA for the real driver.**

## 7. Order and hazards

### Start [linux H, D]

1. Checks: clock 13 on (section 3), the port known, HDMI mode (section 2).
2. Audio clock gate: open.
3. FIFO control: 0x8207.
4. Sample clock divider: 0x0008_ca00.
5. FIFO control: 0x3028.
6. Format: 0x0002_0900.
7. Thresholds: 0x0808_0e1c on D0.
8. Audio bus configuration: 0x0c00_0003.
9. Channel map: 0x0000_0010.
10. Audio packet configuration: 0x2100_2003.
11. Clock regeneration: 0x0100_1800, then both CTS registers.
12. The audio infoframe (section 5).
13. The DMA channel, with a ring full of zeros **as subframes**, or the CPU's
    first words.
14. FIFO control: 0xb02e, which is 0x3028 with the three W1C bits, since the FIFO
    was on and empty from step 5 [derived].

Linux has the FIFO on before any data comes, so this is known to be harmless. A
television can take a second to unmute [unverified]: start early and keep playing
zeros.

### Stop [linux H, D]

1. Stop the DMA channel (section 6) first, while the FIFO still drains.
2. FIFO control: 0x8006, which turns it off and clears the errors.
3. Clear bit 4 of the packet memory configuration. No need to wait.
4. FIFO control: 0x0001, then 0x0002, then 0x0200: reset, clear the overflow,
   flush.

Leave the picture's registers and the clock gate as they are.

### Mute

Play zero samples as proper subframes, preambles and channel status going on. The
general control packet's mute (section 2) also blanks the picture on many
displays: don't use it.

### Underrun

Bit 15 or bit 2 of FIFO control says that it happened. With a DMA ring, the ring never
ends, so a writer that is late repeats old sound and doesn't underrun: overwrite
played periods with zeros. If the bits do appear, clear them (write 0xb02e) and count
them. If they come back at once, or the left and right are swapped, stop and start.
Linux does no recovery of its own while playing [linux H].

### Hazards

| Hazard | What happens |
|---|---|
| An HDMI register with the core's clock off | the CPU stalls, no abort [linux H, C] |
| Turning video off (bit 31 of video control) | **locks up the BCM2712** [linux H]. Never write video control |
| Pulsing the resets at 0x10_7c70_0004 | the picture is lost, and the mode must be set again [derived] |
| Writing whole values to scheduler control, packet memory configuration or clock gates | undoes the firmware's settings. Read, change, write |
| Writing to packet memory with bit 16 off | Linux takes it to be an error [linux H] |
| The C layout of thresholds on D0 | wrong fields, so possibly no DMA requests |
| Request line 10 or 17 | the C silicon's; the channel waits forever, or something else paces it |
| Cached buffers | noise, or old sound |
| DMA running when the board resets or r9 restarts | the ring's memory may be reused: stop the channel first where possible |

Nothing here writes to the PHY, the pixel valve or the scaler, so a mistake should cost
the sound and not the picture.

## 8. Bring-up in stages

Print each value. Leave the watchdog on.

**A. Look, with reads only.**
Do these in order, and stop at the first that fails.

| Step | Read | Good |
|---|---|---|
| A1 | mailbox: clocks 13, 14 and 9: state, rate, measured rate | 13 is on and above the pixel clock |
| A2 | r9's display: which channel shows the screen | 0, so HDMI0 |
| A3 | 0x10_7c70_0004 and 0008 | the port's reset bit is 0; note the gate bit |
| A4 | `hdmi` 0x1c8, bit 0 | 1 |
| A5 | **`hdmi` 0x0e8, bits 1:0** | **3 is HDMI, 0 is DVI** |
| A6 | `hd` 0x44 (0x48) | bit 31 is 1 |
| A7 | `hdmi` 0x0ec, 0x0f0, 0x0f4, 0x104; `rm` 0x18; `phy` 0x2c | the clocks of section 3 agree |
| A8 | `hdmi` 0x0c4, 0x0cc; `packet` 0x48 to 0x68 | bit 16; bit 2 if the firmware sends an AVI infoframe |
| A9 | `hdmi` 0x0d0, 0x0d4, 0x0a8, 0x0c0; `hd` 0x10 to 0x20 | anything. **If the firmware has filled these in, compare with this sheet** |
| A10 | DMA channels 6 to 10: control, block address, debug | a channel with both address and active 0 |

Reading DMA debug clears its error bits, and a read of FIFO control changes nothing.
The A1 mailbox call writes to the mailbox, as r9 already does.

Also worth having: the EDID, by tag 0x0003_0020 [public: mailbox wiki], block 0
then 1. Whether the Pi 5 answers it is [unverified]. In a CTA extension, bit 6 of byte
3 is "basic audio" [public: CEA-861].

**B. If A5 says DVI:** add `hdmi_drive=2` to `config.txt`, start again and repeat
A. If it is still DVI, do "Changing DVI to HDMI" in section 2. Good: A5 reads 3 and the
picture is there.

**C. The infoframe.** Open the clock gate and send the audio infoframe. Good: the
gate bit reads 0, status bit 4 becomes 1 within 100 ms, the picture is unharmed.

**D. The FIFO, by the CPU.** Steps 3 to 12 of the start. Read each register back;
all but FIFO control should read as written [unverified]. Then, before any data, FIFO
control should show empty (bit 10). With interrupts off, write zero subframes until
full (bit 11), count them, and time how long it takes to become empty. Good: the count
gives the depth, and count / time is 96,000 a second. That proves the clock
and divider without a listener. Stop after 1000 words at most if full never comes.

**E. A tone, by the CPU.** One core, a loop, 2 seconds of a 1 kHz square wave at a
low level (48 frames to a period, +/-2000). Good: it is heard, at the right pitch. Bits 1, 2 and 15 stay 0 after clearing. If
all counts are right and nothing is heard: mode, infoframe, then bits 26 and 27 of
0x0a8, then preambles.

**F. The DMA channel alone.** Copy 4 KiB from memory to memory, with no request line:
transfer information 0x0005; source information 0x5300, destination
information 0x5300, each with its address's bits 39:32. Good: the bytes agree, the interrupt
comes once, the block address reads 0.

**G. DMA to the FIFO, once.** One block of 384 frames that ends. Good: it takes 8 ms,
less what the FIFO holds, and not microseconds. At once means that the request line isn't
pacing it; never means that it doesn't ask (bit 3 of the channel's control shows it).

**H. The ring.** Tone for a minute. Good: 125 interrupts a second, no errors, no
clicks. Then stop and start ten times, then a device.

HDMI1 is the same with its own column. Do it last, with the cable moved.

### What stage A found on the board

2026-12-29, Pi 500+, 1080p60 on HDMI0 [board]:

| Step | Read | Meaning |
|---|---|---|
| A1 | clock 13 on, 648 MHz; clock 14 on, 324 MHz; clock 9 "off", yet measured at 148.5 MHz | the registers can be read. Clock 9's state says nothing |
| A3 | resets 0, gates 0 | the audio clock runs already |
| A4 | hot plug 1 | |
| **A5** | mode 0x000c_b00b | **HDMI**, asked for and in effect. `hdmi_drive` isn't needed |
| A6 | video control 0x8001_0000 | video on. Two reads of the frame count in a row were the same, as they were too close |
| A7 | 1920+88+44+148 by 1080+4+5+36; PLL 0x9810_0000, divider 0x407 | 2200 x 1125, and 148.5 MHz by section 3's formula, with bits 30:0 and 9:0 |
| A8 | configuration 0x0001_0014, status 0x14 | packets 2 and 4 are sent |
| A9 | FIFO control 0x420, thresholds 0x0080_8081; map 0x7654_3210; bus 3; packets 0x2100_0403; N 0x0c00_0000 | sound isn't set up: these look like the values after a reset |
| A10 | channels 6 to 10: no block address, not active | all are free |

**Packet 4 isn't free**: the firmware sends its source infoframe (type 0x83, "Raspberry Pi") from
there. So the place of a packet doesn't have to be its type's. Writing the audio infoframe to
packet 4 replaces it, which costs only the name that a display may show.

The firmware refuses the EDID tag (0x8000_0001).

### What stages C to H found on the board

2026-12-29, the same board, by the trial in commit aaba6f8. Graham heard the tones [board]:

| Stage | Found |
|---|---|
| Registers | each keeps what is written: divider, format, thresholds, bus, map, packets and N |
| C | the infoframe goes out from packet 4, and the picture stays |
| D | the FIFO took 66 words before it was full, some of which it played meanwhile, so it holds about 64. They lasted 661 us, which fits 96,000 words a second |
| E | 3 s of samples by the CPU took 2999 ms |
| F | the copy was right, with one interrupt |
| G | a period of 8 ms ended after 7.7 ms, so the request line paces it. The channel ends with its block address 0 and bit 0 clear |
| H | 1250 interrupts in 10 s, which is exact; no error; the FIFO never ran dry. Ten stops and starts went well |

So the values of sections 3 to 7 are right as they stand, for 1080p60 on HDMI0. Not tried: HDMI1,
other modes, parity by the hardware.

## 9. Open questions

| Question | Settled by |
|---|---|
| Is the firmware's link HDMI or DVI; does `hdmi_drive` count? | A5, B |
| Is the audio clock's gate open? | A3 |
| FIFO depth; the thresholds' unit | D |
| Does the hardware need our preambles 2 and 4, or only 8? | E |
| Does the hardware's own parity work (0x3128)? | E |
| Do clocks 13 and 14 answer on the mailbox? | A1 |
| Does the DMA block match the BCM2711's DMA4 in each bit used here? | F, G |
| Can the display play sound at all? | its manual, the EDID |

## Public documents

- BCM2711 ARM Peripherals, Raspberry Pi: chapter 4, DMA. It says nothing of HDMI sound.
- `config.txt` and legacy `config.txt` pages, raspberrypi/documentation.
- Mailbox property interface, wiki of raspberrypi/firmware.
- README of Circle, github.com/rsta2/circle.
- HDMI 1.4b, CEA-861 and IEC 60958-1 and -3: **from general knowledge of these
  standards; the texts were not open while this was written.** Section numbers may
  be off. The N and CTS formula and the checksums were recomputed.
- alsa-lib, for the word layout and preamble codes. It is user space and not Linux, and is LGPL;
  used for facts as Linux is.
