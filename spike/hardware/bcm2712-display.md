# BCM2712 display: reference sheet

What M9's screen work is written from. As in `milestones/M11.md`, Linux gives
hardware facts only, in our own words here, and a session that hasn't opened
Linux writes the drivers that need them. **Board** marks what a throwaway kernel
measured on the Pi 500+ (D0 silicon) on 2026-12-27, with a 1920x1080 monitor on
the first HDMI port.

## The firmware's framebuffer (mailbox tags)

Tags are from the public mailbox wiki and 9front's `bcm/vcore.c`.

- The firmware makes a 1920x1080 framebuffer at every start, with or without a
  monitor. It is at 0x3f80_0000 for 16 bits and 0x3f40_0000 for 32, and the
  tree's memory nodes leave it out. **Board**
- `framebuffer_depth=32` in `config.txt` sets the depth. The set-depth tag
  answers with the depth asked for and changes nothing: only the pitch is
  true. **Board**
- A virtual height of 2160, for two buffers, is refused with 0x8000_0001. The
  virtual offset tag says it took 1080, but there is no memory behind it.
  The set-vsync tag 0x4_800e answers in 7 us, so it doesn't wait. **Board**
  So the firmware has no way to draw without tearing.
- Pixels are little-endian words with blue in bits 7:0, green in 15:8, red in
  23:16, when the pixel order tag 0x4_8006 is set to 0. The board answers 0
  before anyone sets it, and QEMU 1, which swaps red and blue.
- QEMU's `raspi4b` starts at 640x480 and 16 bits, and does change the depth.

## Speed of filling 1920x1080 at 32 bits **Board**

| Memory type | Time |
|---|---|
| Device | 33 ms |
| Normal, uncached | 11 to 14 ms |

One 32-bit write at a time, with a bounds check on each. A frame is 16.7 ms.

## The frame signal

Pixel valve 0 feeds HDMI0 and pixel valve 1 HDMI1. Their nodes are
`brcm,bcm2712-pixelvalve0` and `1`, at 0x10_7c41_0000 and 0x10_7c41_1000, with GIC
SPIs 0x65 and 0x6e, level. The stock tree marks both nodes `disabled`, though the
firmware runs them.

| Register | Offset | Use |
|---|---|---|
| Interrupt enable | 0x24 | bit 7: start of the vertical front porch, when the last visible row has been sent |
| Interrupt status | 0x28 | the same bits; write 1 to clear |

The firmware leaves the enable register at 0. With bit 7 enabled: 120 interrupts in 2 s, every gap 16,666 us. **Board**

## The scaler (HVS), which reads the pixels

`brcm,bcm2712-hvs` at 0x10_7c58_0000, also marked `disabled`. Register 0 read
0x2454. The offsets below are for D0 silicon, and C1's differ.

Channel `n`'s registers start at 0x100 + 0x40 * n. Channel 0 is HDMI0's.

| Offset in channel | Register |
|---|---|
| 0x10 | the display list to use next, a word index in bits 11:0 |
| 0x18 | status: scan line in bits 12:0, mode in 14:13 (2 is running), frame count in 21:16 |
| 0x1c | the display list in use, a word index in bits 11:0 |

Display lists are 32-bit words from 0x4000, 4096 of them. Word indexes below count
from there. A list is a chain of entries. In an entry's first word:

- bit 31: the end of the list, and nothing else in the entry counts
- bit 30: the entry is a plane to show; without it, it is skipped
- bits 29:24: how many words further on the next entry is

The firmware's lists (**Board**) put an entry every 32 words: a plane, seven
skipped entries and an end, 257 words in all. They start at 32, 352, 672 and
992, and the last ends at 1248. Channel 0 used the one at 672. Channel 1 was
running at 640x480 with nothing plugged in, on the empty list at 0. Words from
1280 up are free.

The plane that shows the framebuffer:

| Word | Value read | Meaning |
|---|---|---|
| 0 | 0x600c_c007 | the bits above; no scaling; the pixel format |
| 1 | 0 | position |
| 2 | 0x0000_fff0 | alpha |
| 3 | 0x0437_077f | source size less one: 1080, 1920 |
| 4 | changes | the hardware's own |
| 5 | 0 | address bits 39:32 in bits 7:0, and buffer settings |
| 6 | 0x3f40_0000 | address bits 31:0 |
| 7 | 0x0000_1e00 | pitch |

The address is the Arm's physical address.

## Flipping

- Use two lists that differ in the plane's address. Writing a list's index to
  "the display list to use next" (0x10) takes effect when the scaler starts its
  next frame, whichever line it is on, and 0x1c then reads as that index.
- The scaler has already started a frame when the front porch interrupt comes:
  the line reads 0 to 8. So 0x1c in the handler says which list the frame now
  starting uses, and if it is the new one, the old buffer is free.
- 300 flips from a process, asked for at lines from 30 to 975: each showed at the
  next interrupt, in 4985 ms for all. The error registers 0x2c and 0x230 of the
  scaler stayed 0. **Board**
- Changing the address in the list in use works too, at 60 frames a second, but
  nothing then says which address a frame took.
- Resetting the board with the second list and buffer in use is fine: the
  firmware sets the display up again. **Board**
