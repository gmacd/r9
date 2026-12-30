# RP1's Ethernet: reference sheet

What S-69's fix and M22's driver (T17 to T19) are written from. Facts only, in our own words. As for M11
and M13, whoever writes the code reads this sheet and the public manuals, and does not open the Linux sources.

Part 1 is all that S-69 needs. Part 2 is for the driver.

Sources, named in brackets:

- [tree] `aarch64/lib/bcm2712-rpi-500.dtb`
- [rp1] RP1 Peripherals datasheet, build 2023-11-07: 2.3 to 2.5 and chapter 7. It documents the block around the MAC
  (`eth_cfg`) to the bit, and says nothing of the MAC's own registers.
- [amd] AMD's register reference for Zynq UltraScale+, ug1087, module GEM. The same Cadence MAC, another version.
- [mchp] Microchip's SAMA5D2 data sheet, DS60001476G, chapter 40 (GMAC). The same family, older.
- [am011] AMD's Versal manual, "RX Descriptor Words". The same family, newer.
- [linux] Raspberry Pi's Linux 6.18.70, branch `rpi-6.18.y`, commit 81aa0c613946. Files in section 15.
- [mainline] Linux 7.4 in development, commit f69035c81d74, to compare.
- [log] Boot logs of a Pi 5 and a Compute Module 5 on the web, seen as search extracts only.
- [pcie], [usb] `bcm2712-pcie.md`, `rp1-usb.md`
- [ours] A conclusion or a choice made here, which no source states.

**Nothing in this sheet was seen on the board yet**, but for what is quoted from [pcie] and [usb]. An offset or bit with both
[linux] and a manual has two independent sources. All registers are 32 bits wide and little-endian.

# Part 1: stopping the MAC when r9 takes over

## 1. Where it is

| Block | RP1 address | From BAR1 | CPU address with r9's window |
|---|---|---|---|
| `eth`, the MAC | 0x4010_0000, 16 KiB | 0x10_0000 | 0x1f_0010_0000 |
| `eth_cfg`, what RP1 puts around it | 0x4010_4000 | 0x10_4000 | 0x1f_0010_4000 |
| `clocks_main` | 0x4001_8000 | 0x1_8000 | 0x1f_0001_8000 |

- The MAC's node is `ethernet@100000` under `rp1`, compatible `raspberrypi,rp1-gem` and then `cdns,macb`. Its `reg` is
  0xc0_4010_0000, length 0x4000. RP1's `ranges` turn 0xc0_4000_0000 + x into PCI x, and the root complex's `ranges` turn PCI x
  into CPU 0x1f_0000_0000 + x [tree]. So the node's address goes the same way as a USB controller's.
- `eth_cfg` has no node. Its address comes from the datasheet, 0x4000 above the MAC [rp1 7.1].
- `eth_cfg` has RP1's atomic aliases: +0x2000 sets bits and +0x3000 clears them. **The MAC has none** [rp1 2.3], so its
  registers are changed by reading and writing.

## 2. The registers that are needed

In the MAC. Every offset and bit here is in [linux] and in [amd], unless it says otherwise.

| Offset | What | Bits |
|---|---|---|
| 0x000 | network control | 2 receive on; 3 transmit on; 4 MDIO on; 9 start to transmit; 10 halt after the frame being sent; 19 low power idle |
| 0x010 | DMA configuration | 30 descriptors have 64-bit addresses; 23:16 receive buffer size, in 64 bytes; 4:0 burst length |
| 0x014 | transmit status | 3 the transmitter is active (read only); 8 a bus error [amd]; the others are cleared by writing 1 |
| 0x018 | receive queue 0, low word | where the MAC is in its ring |
| 0x01c | transmit queue 0, low word | the same |
| 0x020 | receive status | 0 no free buffer; 1 a frame was received; 2 overrun; 3 a bus error [mchp]. Cleared by writing 1 |
| 0x024 | interrupt status, queue 0 | section 10 |
| 0x02c | interrupt disable, queue 0 | a 1 masks that interrupt |
| 0x030 | interrupt mask, queue 0 | reads 1 where masked |
| 0x054 | outstanding bus requests | 15:8 writes, 7:0 reads |
| 0x0fc | identity | 27:16 kind, 2 or more for this family [linux]; 15:0 revision. 0x0007_0109 is expected [log] |
| 0x280 | how it was built, 1 | 23 is 1 if reading an interrupt status clears it, 0 if writing 1 does |
| 0x294 | how it was built, 6 | 7:1 say which of queues 7 to 1 exist, queue 0 always does; 23 can do 64-bit addresses |
| 0x4c8, 0x4d4 | high words of all transmit queues, of all receive queues | used only if 0x010 has bit 30 |

Further queues, n from 1 to 7: interrupt status 0x400 + 4(n-1), transmit pointer 0x440 + 4(n-1), receive pointer 0x480 + 4(n-1),
interrupt disable 0x620 + 4(n-1), interrupt mask 0x640 + 4(n-1). [amd] confirms queue 1 only.

In `eth_cfg` [rp1 7.1]:

| Offset | What | Bits |
|---|---|---|
| 0x00 | control | 4 powers the MAC's memories down; 3 passes the MAC's bus errors on. Both 0 after reset |
| 0x04 | status | 0 link; 2:1 speed, 2 is 1 Gbit/s; 3 duplex; 4 and 5 an illegal burst was read, was written, "will need block reset" |
| 0x14 | clock generator | 7 on, 1 after reset; 6 kills it; 5:4 speed asked for by the MAC; 3 use 1:0 instead; 9 delays the transmit clock |

## 3. May the registers be touched at all

- The MAC's register clock and its bus clock are both `clk_sys` [tree], RP1's core clock. Linux marks that clock as one that is
  never turned off [linux]. The UART's registers and RP1's fabric hang on it too, and r9 uses those already. So
  **if RP1 answers at all, this clock runs**, and the feared hang for want of it is unlikely [ours].
- Two more clocks go to the MAC: `clk_eth`, 125 MHz, for sending, and `clk_eth_tsu`, 50 MHz, for time stamps [tree]. Linux
  turns on all of them before its first access. So it doesn't show whether the registers answer with these two off.
- Both can be read first, without touching the MAC. They are in `clocks_main`, which r9 maps for the UART:

| From BAR1 | Clock | Bits [linux] |
|---|---|---|
| 0x1_8064 | `clk_eth` control | 11 on; 9:5 source |
| 0x1_8068 | `clk_eth` divisor | 7:0 |
| 0x1_8134 | `clk_eth_tsu` control | 11 on; 9:5 source, 0 is the crystal |
| 0x1_8138 | `clk_eth_tsu` divisor | 7:0 |

- **`clk_eth` off doesn't mean that the MAC isn't receiving.** The receive side runs on the PHY's own clock, which arrives with the
  data [ours; `eth_cfg` lists the two as separate clocks, rp1 table 140].
- Whether RP1's reset block at 0x4001_4000 holds the MAC in reset can't be read: no source says what is in it. Linux never touches it,
  nor `eth_cfg`, in either tree, and still uses the MAC, also after a reset of the PCIe link. So on every start that Linux knows, the
  MAC is out of reset [ours].
- By default RP1 hides the MAC's bus errors [rp1 table 134]. So a wrong offset reads as some value and doesn't fault. **Check the
  identity at 0x0fc before believing anything else**: all zeros, all ones, or a kind below 2 mean that this isn't a MAC that answers as expected.

If r9 finds one of the two clocks off, it should print that and go on. Turning a clock on is not needed for the stop as far as is
known, and refusing would leave a receiver on. The check for a pending SError that `usb.rs` makes belongs after the first read of
`eth_cfg`, after the first read of the MAC, and at the end.

## 4. The stop, step by step

Before RP1 becomes a bus master, on every boot, whether or not there are USB controllers:

1. Find the node and map the MAC. Print the two clocks and `eth_cfg`'s control, status and clock generator.
2. Read 0x0fc and check it. If it is all zeros or all ones, no MAC answers: say so, write nothing, and leave out steps 3 to 9 [ours].
   Such a block is most likely in reset or without its bus clock, and then has no DMA, or the access itself failed. `keep_from_memory` would
   take USB away for nothing, above all on a start from the SD card, where the firmware may not have used the MAC. With any other unknown
   identity something does answer, and the offsets may be wrong: treat the MAC as one that can't be stopped (step 9).
3. Read and print what the firmware left, **before anything is written**, as later steps destroy it: 0x000, 0x004, 0x010, 0x014,
   0x018, 0x01c, 0x020, 0x030, 0x054, 0x280, 0x294, 0x4c8, 0x4d4, and the pointers of the queues that 0x294 names. Read 0x024 last,
   as reading may clear it.
4. Write 0x000 back with **bits 2 and 3 clear**, and also 9, 10 and 19. The other bits stay. One write stops both ways.
5. Read 0x000 back. That pushes the write to the MAC, since writes over PCIe are posted, and shows whether the bits are 0.
6. Mask everything: write all ones to 0x02c, and to the disable register of each further queue that exists.
7. Wait 1 ms, then read 0x018 and 0x014. Read 0x018 again after another millisecond. The stop has worked if 0x000 still has bits 2 and 3
   clear, 0x014 has bit 3 clear, and the receive pointer is the same twice.
8. Clear what is pending: all ones to 0x014 and 0x020; read each queue's interrupt status and, if bit 23 of 0x280 is 0, write all ones
   to it. Read any register of the MAC, to push the writes.
9. If a check of step 7 fails, or step 2 found an unknown identity that is neither all zeros nor all ones [ours], call `keep_from_memory`, as for a USB controller that can't be stopped, and say why.

Then RP1 may become a bus master. Leave the PHY, MDIO, the clocks and `eth_cfg` as they are.

Why, and what each source says:

- **Clearing bit 2 stops reception at once and empties the receive pipeline. The receive pointer stays** [amd] [mchp].
- **Clearing bit 3 stops transmission at once, also in the middle of a frame, and puts the transmit pointer back to the start of its ring**
  [amd] [mchp]. That is why 0x01c is read first. A frame cut off on the wire is lost, which is harmless here.
- Bit 10 is the gentle way: it waits for the frame that is being sent. Linux uses it only to repair a
  transmit error, and then waits up to 14 ms for bit 3 of 0x014 to clear, one long frame at 10 Mbit/s [linux]. r9 has no frame of its own to save.
- Linux stops the MAC like this: both enables off in one write, both status registers cleared, then for every
  queue all interrupts masked and their status cleared [linux] [mainline]. The checks in steps 5 and 7 and the wait are ours.
- Masking is for tidiness: the MAC's interrupt goes nowhere until r9 turns on RP1's source 6. If that source's
  configuration, BAR1 + 0x10_8020, isn't 0, the firmware used it; `rp1.rs` sets it up again when a driver attaches.

### DMA that is under way

- **No register is known that says "the receive DMA is idle"**, and Linux waits for nothing: it frees its buffers right after the write
  that stops the MAC [linux] [mainline].
- Turning receive or transmit off is one of only two things that end a burst early; the other is a bus error [mchp 40.6.3.4]. So the engine doesn't
  finish the frame, but requests that are already on RP1's fabric can't be taken back.
- How much that is has a bound: 0x054 limits the writes under way. The tree asks for at most 8, and a burst is at most 16 beats of 16 bytes, so
  2 KiB. PCIe at 5 GT/s and 4 lanes moves that in about 1 us. **1 ms is our own, generous figure.**
- The receive pointer is "valid and stable" only while receive is off [mchp]. So two equal reads support the stop, but they don't prove that no
  write is left. On the transmit side bit 3 of 0x014 is a true answer.
- With bus mastering off, a write by the MAC can't leave RP1. Whether it is answered with an error or waits inside RP1 isn't known. One that
  waits would go out when bus mastering comes on, **to its old address, even though the MAC has been stopped**. Bit 3 of 0x020 and bit 8 of
  0x014 tell errors: if either is set in step 3, writes were refused rather than kept.

### Where an old write would land

Take the high word of the receive pointer from 0x4d4 if bit 30 of 0x010 is set, else 0. That is the address on PCI, as RP1 passes addresses
below 512 GiB straight on [usb 4].

| Old address | With r9's windows [pcie 5] |
|---|---|
| near 0x3b00_0000, as the firmware's USB had [usb 6] | in no inbound window, so it reaches no memory |
| below 0x40_0000 | RP1's own registers, by way of the root complex. Bad, but not expected |
| 0x10_0000_0000 + x | **memory at x. The dangerous case** |

The descriptors hold the buffers' addresses, and they are in memory at the old ring. The pointer alone doesn't show those, but with
bit 30 of 0x010 clear no buffer can be above 4 GiB, and then only the first two rows are possible [ours]. The firmware's one window was
PCI 0x3b00_0000, 8 MiB, to the same CPU address [pcie 5]. So the ring, at CPU 0x3b..., could be read from memory to see the buffers, if r9
hasn't used that memory.

## 5. What is uncertain in part 1, and the boot that settles it

Steps 1 to 3 alone are a boot that only reads. The one side effect is that 0x024 may be cleared. What each answer means:

| Read | If | Then |
|---|---|---|
| 0x0fc | 0x0007_0109 | the offsets are those of this sheet |
| 0x000 | bits 2 and 3 are 0 | the firmware stops the MAC, and S-69 never was a danger; the stop stays as insurance |
| 0x000 | bit 2 is 1 | it left it receiving, as it did with USB |
| 0x018, twice, 100 ms apart, while the build host sends broadcasts | it moves | frames are still being taken, so the DMA works or fails quietly |
| 0x020 and 0x014 | the bus error bits are set | RP1 refuses writes with bus mastering off |
| 0x010 bit 30, 0x4d4, 0x018 | as in the table above | whether the old addresses could reach memory |
| 0x294 | bits 7:1 | how many queues have to be masked and read |
| 0x280 bit 23 | 0 or 1 | how interrupts are cleared |
| clocks and `eth_cfg` | on, and link and speed set | what the firmware left; compare a netboot with a start from the SD card |

Do it on a netboot and on a start from the SD card. The SD card start is also what shows whether the registers answer when the
firmware hasn't used the MAC; read `eth_cfg` first there, and look for a pending SError before the MAC is read.

What stays open after it: whether a write can wait inside RP1. Only a write test shows that.

# Part 2: for the driver

## 6. What it is

- Cadence GEM_GXL 1p09: 10, 100 and 1000 Mbit/s over RGMII, 64-bit addresses and 128 bits of data on an AXI bus, four address filters, full store and
  forward only [rp1 7]. So the MAC takes a whole frame into its own memory before it writes any of it, and bad frames never reach ours.
- Interrupt source 6, level high, so INTID 166 with IACK [tree] [pcie 3]. One interrupt for all queues.
- Tree: `phy-mode = "rgmii-id"`, `phy-handle` to `ethernet-phy@1`, `cdns,aw2w-max-pipe` and `cdns,ar2r-max-pipe` of 8, `cdns,use-aw2b-fill`,
  `phy-reset-gpios` GPIO 32 active low, `phy-reset-duration` 5 [tree]. The two `max-pipe` properties are **one byte long**, not a cell.

## 7. Clocks and `eth_cfg`

- `clk_eth` is to be 125 MHz and `clk_eth_tsu` 50 MHz [tree] [rp1 2.5.3]. Sources of `clk_eth`: 0 the core PLL's second output, which the tree
  sets to 125 MHz, 1 the core PLL, 2 the video PLL. `clk_eth_tsu` takes source 0, the crystal, with divisor 1 [linux].
- r9 sets a clock as it does UART0's: off, divisor, source, on. **If the firmware left `clk_eth` on, leave it alone**, as its PLLs aren't ours to
  set up [ours].
- `clk_eth` stays at 125 MHz at every speed. RP1's generator divides it by what the MAC's configuration asks for [rp1 table 139]; Linux
  marks this chip as one that changes the clock by itself [linux].
- Linux leaves `eth_cfg` alone. Its bit 9 at 0x14, a delay of the transmit clock, must stay 0, as the PHY makes the delay [ours].
- Its own interrupt enables at 0x20 have bit 0 for the MAC, 0 after reset [rp1]. Linux never sets it and gets its interrupts. So either
  source 6 comes straight from the MAC, or the firmware sets it. Read 0x20 on the board before relying on either.

## 8. The PHY

**MDIO.** Bit 4 of 0x000 on. MDC is `clk_sys` divided, and at most 2.5 MHz. At 200 MHz the divisor is 96, which is 5 in bits 20:18 of 0x004, for 2.08 MHz [amd]
[linux]. For one access: wait until bit 2 of 0x008 is 1, write 0x034, wait for the bit again, and for a read take bits 15:0 of 0x034.

| Bits of 0x034 | Clause 22 |
|---|---|
| 31:30 | 1 |
| 29:28 | 2 to read, 1 to write |
| 27:23 | PHY address |
| 22:18 | register |
| 17:16 | 2 |
| 15:0 | data |

An access is 64 cycles of MDC, so about 31 us. Linux gives up after 1 s; 1 ms is enough for r9 [ours].

**Which.** Broadcom BCM54213PE at address 1. Registers 2 and 3 are expected to read 0x600d and 0x84a2. The BCM54210E is 0x84a0, and mainline
takes the two for the same [linux] [mainline].

**Reset.** GPIO 32, low is reset. Hold it 5 ms [tree]. The tree gives no delay after it, and Linux then waits for none, though it has an optional
property for it, as some PHYs don't answer on MDIO right away [linux]. r9 should read register 2 until it gives 0x600d, for up to 100 ms [ours].
The pin is in bank 1, from BAR1 [linux]:

| | Offset | |
|---|---|---|
| status, control | 0xd_4020, 0xd_4024 | function 5 is plain GPIO |
| pad | 0xf_4014 | bits as in [pcie 4] |
| output, output enable, input | 0xe_4000, 0xe_4004, 0xe_4008 | bit 4; +0x2000 sets and +0x3000 clears |

Set the level, then the enable, then the function, so that it doesn't glitch.
**A reset loses what the firmware set up**, and the link takes seconds to come back. Whether r9 needs it at all is a choice: without it, r9 keeps a
link that works. Linux always does it.

**Delays.** `rgmii-id` asks the PHY to delay both clocks against their data. The registers, all [linux] only, as Broadcom publishes none:

- Receive: register 0x18 has pages. To read page 7, write 0x7007 and read 0x18. **Bit 8 is the delay**. Write the value back with
  bit 15, which allows the write, and 7 in bits 2:0.
- Transmit: register 0x1c has pages too. To read page 3, write 3 << 10 and read bits 9:0. **Bit 9 is the delay**. To write, add bit 15, the page in 14:10
  and the value in 9:0.
- Without the right delays the link comes up and frames arrive with bad checksums, or none do. Look at the counters at 0x190 and 0x158.

**Other settings Linux makes.** None is needed for a first link [ours].

- Expansion registers: write the number to register 0x17, use 0x15 for the data, then write 0 to 0x17. In 0x0d00, bit 0 has the PHY do low power
  idle by itself, hidden from the MAC; Linux clears it.
- `brcm,powerdown-enable` lets the PHY sleep without a cable: page 0x0a of register 0x1c, bit 5 on, and page 5, bit 1 off.
- After the power down bit of register 0 is cleared, the PHY ignores all else for 40 us. While the bit is set, writes to other registers are lost.
- `led-modes` 0 and 8 are the two LEDs' meanings: link with activity, and link.

**Link.** The registers of IEEE 802.3 clause 22 do. The tree gives the PHY no interrupt, so Linux asks it about once a second. Register 1 bit 2 is the link and
keeps a loss until it is read, so read it twice for the state now; bit 5 says that negotiation is done. The speed is the best mode both sides have: 9 against 10
for 1 Gbit/s (bit 9 against 11, full duplex), then 4 against 5. `eth_cfg` 0x04 shows what the PHY signals on RGMII, a second opinion that costs no MDIO.

## 9. Descriptors

With 64-bit addresses a descriptor is four words, 16 bytes; with time stamps on, six words, 24 bytes. r9 needs the first form. RP1 memory addresses are
0x10_0000_0000 + x [usb 4], so the high word is never 0.

| Word | Receive [mchp] [am011] [linux] | Transmit [mchp] [linux] |
|---|---|---|
| 0 | address 31:2 or 31:3; 1 last of the ring; 0 is 1 when it is ours, 0 when it is the MAC's | address 31:0, any byte |
| 1 | 12:0 length, and 13 with jumbo frames; 14 first and 15 last buffer of a frame; 23:22 checksums: 1 IP was right, 2 and TCP, 3 and UDP; 31:24 which filter matched | 31 is 1 when it is ours, 0 when it is the MAC's; 30 last of the ring; 15 last buffer of a frame; 13:0 length; 16 don't add a CRC; 29 too many retries; 27 bus error or no buffer in mid-frame; 26 late collision |
| 2 | high address | high address |
| 3 | unused | unused |

- **The owner bits are in different words and mean the same.** For receive it is in word 0, beside the address.
- **Handing over a receive buffer**: word 1 to 0, word 2, a barrier, then word 0 with bit 0 clear. The MAC may take it the moment that word 0 is written.
- **Handing over a frame to send**: make the entry after it ours first, so that the MAC stops there. Fill the frame's entries from the last to the first, in each the
  address, a barrier, then word 1. The first entry's word 1 goes last of all. Then a barrier and the start bit.
- When a frame is sent, **the MAC marks only its first entry** as ours again. The driver does the others.
- Taking a frame: read word 0, a barrier, then word 1. If bits 14 and 15 aren't both set, a buffer was too small or an error came: drop it.
- Mark all receive entries as ours before the first is handed over. A ring of zeros offers the MAC a buffer at address 0 [mainline].
- The high words at 0x4c8 and 0x4d4 serve all queues. So all transmit rings are in one 4 GiB, and all receive rings in one [linux].
- The rings are written before the pointers, and the pointers before the enables: while receive is on, a write to its pointer is ignored [amd]. The same goes for transmit,
  unless it is halted [mchp].
- **Every queue that exists needs a pointer to a valid descriptor**, also those not used: one entry that is ours, with the wrap bit [mchp 40.7.1]. Some
  versions can turn a queue off with bit 0 of its pointer; neither tree claims that for RP1.
- The MAC can read descriptors ahead. 0x2a4 says how many, 15:12 for transmit and 11:8 for receive: 0 is none, v is 2^v. Linux leaves that much room after each
  ring on two other chips and not on RP1 [linux]. Leaving 256 bytes costs nothing [ours].

**Sizes.** The receive buffer is in 64-byte units, for queue 0 in 0x010 and for queue n in 0x4a0 + 4(n-1). 0 is forbidden [amd]. For frames of 1518 bytes with a VLAN tag take
1536, which is 24, and set bit 8 of 0x004. Linux has rings of 512 entries each [linux]; 256 is enough to start [ours].

**Memory.** RP1's DMA isn't coherent [usb 4]. Rings are uncached, as for USB. Buffers either too, or clean before sending, and invalidated both before they are handed
over and after they come back, in whole cache lines, so aligned to 64 bytes.

## 10. Interrupts

The status, enable, disable and mask registers of queue 0 are 0x024, 0x028, 0x02c and 0x030; of queue n 0x400, 0x600, 0x620 and 0x640, plus 4(n-1). The bits are the same in all four:

| Bit | What | Wanted |
|---|---|---|
| 0 | an MDIO access is done | no |
| 1 | a frame was received | yes |
| 2 | no free receive buffer | no |
| 3 | the transmitter met an entry that is ours | yes |
| 4, 5, 6 | underrun; too many retries or late collision; bus error or no buffer in mid-frame | yes, errors |
| 7 | a frame was sent | yes |
| 10 | receive overrun | yes |
| 11 | the bus answered a DMA with an error | yes, serious |

- How a status is cleared depends on bit 23 of 0x280. **Handle both**: read it, and if the bit is 0 write back what was handled.
- **A frame that completes while its interrupt is masked raises none later** [linux]. So after unmasking: read the mask register, which pushes the write, then look
  at the ring once more, and go on if there is something.
- Source 6 is a level. Clear the MAC's status first, then RP1's IACK, or a second message comes at once [pcie 3]. `rp1.rs` does the IACK after the handler.
- Bit 9, a link change, is for a PCS inside the MAC, which isn't used here. It says nothing of the PHY.
- 0x05c delays interrupts, in units of 800 ns: 7:0 receive, 23:16 transmit. Raspberry Pi's Linux sets 50 us for both; mainline and [amd] don't know the register.

## 11. Bring-up from an unknown state

1. Stop it, by section 4. There is no reset of the whole MAC that a source describes.
2. Clocks (section 7). Identity, 0x280 and 0x294: queues, 64-bit addresses, how interrupts clear.
3. 0x000 to bit 4 only, with bit 5 once to clear the counters. That drops all else that the firmware set.
4. User register 0x00c: bit 0 chooses RGMII, and Linux writes 1 [linux]. Bit 9 of 0x280 tells whether the register exists.
5. 0x004: MDC divisor 5 in 20:18; bus width in 22:21; 17 leave the CRC out; 8 frames to 1536 bytes. The width follows 27:25 of 0x280: 1 gives 0, 2 gives 1, 4 gives 2, for
   32, 64 and 128 bits. For RP1's 128 bits, 2 is expected.
6. The PHY: reset or not, ID, delays, start negotiation.
7. The address, section 13. Hash filters 0x080 and 0x084 to 0.
8. 0x044 to 0: no partial store and forward, which RP1 hasn't got.
9. 0x054: 8 in 15:8, 8 in 7:0, bit 16 for `cdns,use-aw2b-fill` [tree] [linux]. [amd] has no bit 16, and advises leaving the register alone. Mainline doesn't set it at all.
10. 0x010: 4:0 = 16 for bursts of 16 beats; 9:8 = 3 and 10 = 1, all of the MAC's memory; 23:16 the buffer size; 30 on; 6 and 7 off, little-endian; 11, 24, 28 and 29 off.
    **After reset bit 7 can be 1**, which swaps the bytes of packets [amd].
11. Rings, then 0x4d4 and 0x4c8, then the low words of every queue.
12. Wait for the link. Then by speed 0x004: bit 10 for 1 Gbit/s, bit 0 for 100 Mbit/s, neither for 10; bit 1 full duplex; bit 13 to obey pause frames, if negotiated.
13. Interrupts on, then bits 2 and 3 of 0x000 in one write.

**To send**: write 0x000 with bit 9 added, and read it back.

**When the link goes**: mask, bits 2 and 3 off. The transmit pointer is then back at the start of the ring, and the receive pointer where it was. So **before transmit goes on again,
the driver's transmit ring has to begin at entry 0 too**; else the MAC meets an entry that is ours at the start and stops, and with a level interrupt that can go round
for ever. Linux had that fault [linux]. The simplest is to drop what was queued and set the ring up again.

## 12. Faults that are known, and what is done about them

| Fault | What is done | Is it for RP1 |
|---|---|---|
| A start to transmit has no effect, and the queue stands still | Read 0x000 back after each start. After each sent frame, and on a timeout, compare 0x01c with the ring; if frames wait, start again | **Yes**, reported on Pi 5 [linux] |
| The cause of one such case: the MAC had already read the entry after the frame being sent, as ours. The start that follows is ignored while it is busy, and no interrupt comes | The same. The restart must come after the frame before has been sent | **Yes** [linux] |
| 0x01c is an address, not an index | Take the ring's start away before dividing by the descriptor's size | the driver's own |
| A transmit error | Mask; halt with bit 10; wait up to 14 ms for bit 3 of 0x014; if that fails clear bit 3 of 0x000; set the ring up anew; clear 0x014; go on | the family |
| Bus error, bit 11 | Mask, stop both ways, set all rings up anew, start | the family |
| A false bus error with long transmit buffers, by a Cadence erratum on segmentation | No buffer over 0x3fc0 bytes | the family; r9 never comes near |
| Receive stops under load with endless "no free buffer" interrupts | Receive off and on | no, only Zynq-7000 and an old Atmel chip [linux] |
| Wake on LAN | Not offered: RP1's interrupt can't wake the board | **Yes** [linux] |

A driver that looks at the transmit ring after every completion, reads back every start and has a timer of some 100 ms covers the first two [ours].

## 13. The MAC address

- `local-mac-address` in the node, six bytes, all zero in the stock tree. The tree has an alias `ethernet0` for the node [tree]; the firmware is expected to fill the property
  through it (not seen). Read it from the tree that the firmware hands over.
- If it is zero, Linux takes the first valid address in the MAC's own four filters, and else a random one [linux]. After a netboot the first filter probably still has the firmware's.
- Bytes 0 to 3 go to 0x088, byte 0 in the lowest bits, and bytes 4 and 5 to 0x08c. **The low word first**: writing it turns the filter off, and the high word turns it on
  [mchp]. The other three are at 0x090, 0x098 and 0x0a0; write 0 to each low and high word, then only the high word's write turns it on, with
  an address of zeros that no frame has [linux].
- Broadcasts are taken unless bit 5 of 0x004 is set. Bit 4 takes everything. For all multicast, set 0x080 and 0x084 to all ones and bit 6 of 0x004.

## 14. Limits, and what is uncertain in part 2

- Frames: 16383 bytes by [rp1 7], 10240 as Linux sets it, in 0x048 with bit 3 of 0x004. Leave jumbo frames out at first.
- Checksums: receive, bit 24 of 0x004, which **drops** frames with bad ones [amd]; transmit, bit 11 of 0x010. For transmit the checksum in the packet must be 0 beforehand, or short UDP packets come out wrong on one
  relative of this chip [linux]. smoltcp can do them; start without.
- Low power idle: bit 19 of 0x000. It has to be off 50 us before a frame is sent. Leave it off.
- Addresses: Linux limits DMA to 44 bits. r9's need 37.
- At 1 Gbit/s one way there are up to 1.5 million of the smallest frames each second, so interrupts have to be joined, by masking while the ring is emptied.

| Uncertain | How a boot that only reads settles it |
|---|---|
| Queues, bus width, how interrupts clear, reading ahead, the user register | 0x280, 0x294, 0x2a4 |
| Is `eth_cfg`'s interrupt enable needed | 0x20 of `eth_cfg` after the firmware, and 0x1c, the raw state |
| What the firmware's own set-up was | 0x004, 0x010, 0x054, 0x05c: good first values, as they work on this board |
| Does the firmware fill in the address | the tree handed over, and 0x088 and 0x08c |
| Which PHY, and whether the delays are on | needs MDIO, and so writes to 0x034, and to page registers of the PHY which change nothing else. Registers 2 and 3, page 7 of 0x18 bit 8, page 3 of 0x1c bit 9 |
| Is the pin at reset level | input 0xe_4008 bit 4 |

Not settled by reading: the time the PHY needs after its reset, whether the transmit stall comes with r9, and whether RP1 keeps a DMA write and the message after it in order [usb 4].

### Where the two trees differ

- **Not in how the MAC is stopped**: the same registers, bits and order. Mainline first makes sure that its own handlers have ended, so that none turns interrupts on again.
- Only Raspberry Pi's reads 0x000 back after a start, and looks for a stall after every completion. Mainline does so only after bit 3 of the interrupt status, or a timeout.
- Only Raspberry Pi's sets 0x054 and 0x05c.
- The PHY's reset has other properties: `phy-reset-gpios` and milliseconds at the MAC there, `reset-gpios` and `reset-delay-us` of 5000 in an `mdio` node in mainline. r9's tree has the first.
- Only Raspberry Pi's knows the BCM54213PE by name, and refuses wake on LAN.

## 15. What was read

In Raspberry Pi's tree at 81aa0c6139463dd22ed1c9b1c7a70016fc2412b1, in whole or in part:

- `drivers/net/ethernet/cadence/`: `macb.h`, `macb_main.c`, and the messages of its commits up to there that name RP1 or the transmitter
- `drivers/net/phy/`: `broadcom.c`, `bcm-phy-lib.c`, `phy_device.c`; `include/linux/brcmphy.h`
- `drivers/clk/clk-rp1.c`, `drivers/pinctrl/pinctrl-rp1.c`, `drivers/mfd/rp1.c`
- `include/dt-bindings/clock/raspberrypi,rp1-clocks.h`, `include/dt-bindings/mfd/rp1.h`
- `arch/arm64/boot/dts/broadcom/bcm2712-rpi-5-b.dts`, `Documentation/devicetree/bindings/net/cdns,macb.yaml`

In mainline at f69035c81d74357401522b7e4275fa6d7f482a85, in part: `macb_main.c`, `broadcom.c`, `brcmphy.h`, `clk-rp1.c`, `of_mdio.c`, `drivers/misc/rp1/rp1_pci.c`,
`bcm2712-rpi-5-b.dts`, `rp1-common.dtsi`, at the places of the same names.

Both trees make RP1 a bus master before they touch the MAC, so Linux has the gap of S-69 too and is no proof that the firmware stops it.

Not found: Cadence's own guide, and Broadcom's data sheet for the PHY.
