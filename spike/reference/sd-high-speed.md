# High speed for SD cards: 50 MHz at 3.3 V on four lines

Taken on 2026-12-30, as an addition to `sd.md`. **P** and **H** are the same two specifications as there, with section numbers.
**L** is Raspberry Pi's Linux 6.18.70, at 81aa0c613946; "Linux's history" is also that of Linux at f69035c81d74. In `drivers/mmc`, `core/sd.c`, `sd_ops.c`, `core.c`, `block.c`, `host/sdhci.c`,
`sdhci-iproc.c` (Pi 4), `sdhci-brcmstb.c` (Pi 5), the history of the last two, `drivers/pinctrl/bcm/pinctrl-brcmstb-bcm2712.c`, and the boards' device trees. **T** is r9's own
trees in `aarch64/lib`, **Q** the source of QEMU 10.2.1 (`hw/sd/sd.c`, `sdhci.c`, `hw/arm/bcm2835_peripherals.c`, `bcm2838_peripherals.c`).
**Inferred** is our conclusion, which no source says. Nothing here was run. Who wrote this sheet has read Linux and doesn't write the code.
A second reader checked the controller's order and divider, the two `cfg` registers, the CSD bit and CMD6 against the sources on the same day; the wording below has their corrections. The claims on QEMU and on the way back were not checked again.
The simplified P leaves out the timing of the bus (6.6.6, 6.6.7), the levels (6.6), CMD6 against other commands (4.3.10.5) and its examples (4.3.10.6 to 8).

## The card: whether it can

- High speed is optional for cards without UHS-I, and a must for those with it (P table 3-7). It takes up to 0.72 W, 200 mA at 3.6 V, in place of 0.36 W (table 3-6, 4.3.10.3).
- **CMD6 is there** from version 1.10 on (P 4.3.10.1). Two ways to know, and P allows either:
  - *Bit 10 of the command classes*, which is bit 94 of the CSD (classes are 95:84, P 5.3, 4.7.3). r9 has the CSD already, so this one needs no new transfer; there it is 8 bits lower, as in `sd.md`.
  - *The version in the SCR*, bits 59:56: 0 is 1.0 or 1.01, without CMD6; 1 is 1.10; 2 is 2.00 or later (P 5.6). The SCR is read with CMD55 and ACMD51, argument 0, R1, one block of 8 bytes.
    P calls the version informative and wants the support bit looked at too. L looks at both. **Inferred:** the class bit is enough.
- **An old card** takes CMD6 for an illegal command: no answer, no change of state, and bit 22 in the *next* status (P 4.6.1). The host sees a command timeout.
  So after a CMD6 without an answer send CMD13 once and drop its error bits, or the next command seems to fail.

## CMD6 (P 4.3.10, table 4-32)

Only in the state `tran`. The answer is R1, then **one block of 64 bytes on the data lines**, as in a read of one block. CMD16 has no effect on its length. The limit is 100 ms.

The argument: bit 31 is 0 to check, which changes nothing, and 1 to set; 30:24 are 0; 23:4 are groups 6 to 2, four bits each, where F leaves a group as it is;
3:0 is group 1, the speed of the bus: 0 default, 1 high speed, F as it is.

So **check is 0x00FFFFF1, set is 0x80FFFFF1, back to default is 0x80FFFFF0.** The other groups stay at F: driver strength works only at 1.8 V, and the power limit is of no use here.

The status comes with its highest bit first, so bit b is in byte (511 - b) / 8. Through the data port, byte 0 is in bits 7:0 of the first word, as in any block.

| Bits | Bytes | |
|---|---|---|
| 511:496 | 0, 1 | the largest current in mA, high byte first; 0 is an error |
| 415:400 | 12, 13 | what group 1 supports; **high speed is bit 401, bit 1 of byte 13** |
| 379:376 | 16, low half | **group 1: after a check what it would be, after a set what it is.** F: not supported |
| 375:368 | 17 | 1 if the busy bits below count, 0 if not |
| 287:272 | 28, 29 | functions of group 1 that are busy; high speed is bit 1 of byte 29. P has them as reserved, so a card may not set them |

- **Go on after the check** if bit 401 is set, the result is 1 and the current is neither 0 nor more than 200 mA. A busy function gives the current one, 0, as its result.
- **After the set** only a result of 1 means that the card has changed. With F in any group nothing has changed in any, and the rest of the status is to be ignored.
- **When it holds:** the card changes within 8 clocks after the end of the status, and the host may go faster 8 clocks after it. So the clock must go on for that long:
  0.32 µs at 25 MHz, 20 µs at 400 kHz. **Inferred:** wait 1 µs or more at 25 MHz after the transfer is complete, before the clock is stopped.
- **A CRC error in the status:** P wants the card's power cycled, as nobody knows then which timing it has. See "The way back".
- It lasts until a set with 0, CMD0 or a loss of power.
- **Afterwards:** the rate in the CSD, bits 103:96, becomes 5A in place of 32 (P 5.3). CMD9 needs the card deselected, so it isn't worth reading. **Inferred:** size, address, width and block
  length stay. P has the width set before CMD6 (its flow for UHS-I), L after it. What is worth a look is CMD13 (`tran`, no error) and data that is known.

**ACMD6 is another command.** It has the same number, but CMD55 before it, no data, and an argument of 2 or 0. Bit 5 of its R1 says that it was taken as an
application command (P 4.3.9.1). CMD6 for the speed has no CMD55. A driver needs two names for them.

## The controller

- **Capabilities, bit 21:** controller and board can do high speed, 25 to 50 MHz (H 2.2.26). H wants it checked first.
- **Host control 1 (28), bit 2:** at 0 the controller puts commands and data out at the falling edge of the clock, at 1 at the rising edge (H 2.2.11). H gives no other effect. The card
  must have changed first (H 3.9). The register is in the word with the power control, so four lines, power and this bit are written together, and no later write may drop it.
- **Host control 2 (3E):** all 0 for this mode: no 1.8 V, no preset values, no tuning (H table 2-44). A full reset leaves it so. The driver strength in it counts at 1.8 V only.
- **Order** (H 3.2.3, 3.9, 2.2.11; L sets the bit with the clock off too, but turns it on again at the old rate and changes the rate in a second step). Nothing may be in progress: both inhibit bits are 0.
  1. Card clock off (clock control, bit 2), then the high-speed bit on. H demands the stopped clock only with preset values, but L always stops it, against glitches.
  2. New divider with the internal clock on. Wait until it is stable, 150 ms at most. (PLL enable is for controllers from version 4.10 on; both boards say 3.)
     Then card clock on. L stops the internal clock as well before a new divider. If it goes on running, which H allows, "stable" may still be 1 from before when it is looked at.
- **Bit first, then speed**, never more than 25 MHz without it. Linux's history tells of a Pi 5 whose pads refused new settings while the clock was above 52 MHz, with CRC errors after it (eMMC only).
- **Divider:** the smallest N with base / 2N at most 50 MHz. That is r9's formula already.

| | base | N for 25 MHz | N for 50 MHz |
|---|---|---|---|
| Pi 5, Pi 500+ | 200 MHz | 4 | 2 |
| Pi 4, EMMC2 | 100 MHz | 2 | 1 |
| QEMU, both controllers | 52 MHz | 2, so 13 MHz | 1, so 26 MHz |

- **A block of 8 or 64 bytes:** the block size is that number, not 512, one block, no automatic CMD12, and 2 or 16 words are read from the port.

## The boards

**Both:** the controller says that it can (bit 21 is set in both values below). L sets the high-speed bit on both, and no quirk, delay or drive strength for this mode is in L or in the trees.
**No tuning:** H has it for SDR104 and perhaps SDR50 only (1.16), and L does none here.
The tree has two supplies, one of 3.3 V for the slot and one for the lines, 3.3 V with its GPIO at 0 and 1.8 V at 1. Both are marked as on at boot (T). High speed changes neither.

- **Pi 5 and Pi 500+,** `brcm,bcm2712-sdhci`: 200 MHz, in the tree and in the capabilities (0x55eec832, 0x8000a527, version 0x1002, read on r9's board, `milestones/M12.md`).
  - Linux's history says that with 200 MHz, DDR50 and everything below it works without tuning of the phase. DDR50 has the same 50 MHz.
  - A second range of registers, `cfg` in the tree, is outside H. Two of them matter here, which L writes and r9 doesn't:
    **0x44**, bits 1:0, the timing of the pads: 2 for SD, 1 for eMMC; it is changed only while the card has no clock, and L sets it to 2 before each change of the clock. Mainline Linux never writes it on this chip. The field also decides whether the controller's own card detect works, so "card inserted" is not to be trusted after a write.
    **0x1ac**, bit 0 limits the slot to 50 MHz and keeps the delay line out; bit 31 makes that bit count in place of the chip's default. This is read from names and comments in L, as there is no manual. L clears bit 0 and sets bit 31 as the tree
    allows SDR50 and SDR104, so there high speed runs *with* the delay line on. Nothing says that 50 MHz needs it. On r9's Pi 500+ both read 0 after a start from the network with no card, on 2026-12-30, before our driver and after it. **A start from the card is still to be looked at.**
    With 0 in 0x1ac the chip's default decides on the delay line, and that isn't known. 0 is plausible for both after a reset, but it may also be that the range always reads as 0: no register in it is known
    to be anything else, so reading alone can't tell. L's own write of 2 to 0x44, with the card clock off, and a look at what is there then would.
  - The tree wants pull-ups on the command and the four data lines. L's driver of the pins knows no strength for them.
  - With a card clock under 400 kHz, writes to registers can be lost (L).
- **Pi 4,** `brcm,bcm2711-emmc2`: 100 MHz. The capabilities in a dump in Linux's history are 0x45ee6432 and 0x0000a525, version 0x1002. The tree names a clock of the firmware, without a rate, and another
  note there says that the capabilities don't follow when that clock is changed. The dump has the high-speed bit on and N = 1, in a mode of UHS-I (SDR25).
  - Accesses of 32 bits only (L). Of two writes to one register within two card clocks one may be lost; L waits four clocks after each write at 400 kHz and below.
  - It may hang when the card clock is under 200 kHz (L).
- **The older controller,** `brcm,bcm2835-sdhci`, the radio's on the board and the card's in QEMU: L leaves the high-speed bit at 0 even at 50 MHz. For its relatives the reason is given: with the bit the data
  isn't held long enough after the edge, and putting it out at the falling edge cures that. No such note was found for EMMC2 or the Pi 5.

## What can go wrong, and the way back

| Seen | Likely |
|---|---|
| no answer to CMD6 | an old card, see above. Nothing has changed |
| the check says no, or the set gives 0 or F | the card stays at 25 MHz. Don't touch the controller |
| data CRC or end bit errors on reads, commands fine | sampling of the data at 50 MHz |
| data CRC error on writes | the card got the data wrong; the block isn't written. The hold time after the edge |
| command timeout, with CRC, index or end bit errors now and then | the command line too: the card doesn't answer a command whose CRC is wrong (P 4.6.1) |
| data timeout | a lost start of the data, or no clock |

The causes of the CRC errors and of the data timeout are **inferred**. Two sides with different timing can also work most of the time, so one good read proves little.

**Before the set** there is nothing to undo. **After it, or when its outcome isn't known**, the sure way is to start again:

1. Free the command and data lines by their resets, then reset the controller fully, which clears the high-speed bit and the width (H 2.2.17). Power, 400 kHz, one line, as at every start.
2. CMD0. It works in every state but `inactive`, and brings back default speed (8 clocks), one line and address 0 (P 4.2.1, 4.3.1, 4.3.10.1).
3. The whole start, without CMD6, to 25 MHz. The address may be a new one. Compare the CID and the size, so that another card isn't taken for the old one.

This is CMD0 in place of the power cycle that P wants after a CRC error; L cycles the power by the supply's GPIO. **Inferred:** enough, as P gives both the same effect on CMD6's functions.

*The short way,* only while commands still work: free the lines, CMD12 and CMD13 until `tran`; divider to 25 MHz with the high-speed bit still on; CMD6 with 0x80FFFFF0, result 0;
8 clocks; card clock off, high-speed bit off, clock on. Speed goes first and the host's bit last. **Inferred** from the limits, which are upper ones; L has no such step. If anything fails, the sure way.

**Proposed:** decide at the start, before the disk is served. Switch, read known blocks at 50 MHz, compare them with the same ones read at 25 MHz, and start again without high speed on any error. Later errors, when
requests run, need the same path with the card's turn held. L does it so: it tries again, and resets the card before the last try, but goes back to high speed.

## What QEMU can test, and what only the board can

- **QEMU's card** has the class bit, the SCR (version 3) and CMD6 with 64 bytes. High speed is in its bits, and a set gives 1. Its controllers have bit 21 and keep the high-speed bit. So the order can be tested.
- **It is no proof:** speed, edge and pull-ups don't exist there. It accepts a function that it doesn't support, returns F for a group asked with F, where a card gives the current function, and leaves the rate in the CSD
  at 32. So a check for F in groups 2 to 6 or "ask with F what is on" acts differently on a card. Refusal, F, busy, no answer and CRC errors need r9's host tests.
- **On the board, print** the capabilities, the version, 28 and 2C before and after, the 64 bytes of both CMD6, on the Pi 5 0x44 and 0x1ac of `cfg`.
- **Then:** 32 MiB or more read twice at each speed with the same sum; writes read back at 25 MHz after a new start; the errors counted, 0 wanted; warm, and with more than one card, one of them old.
- **The time** of 8 MiB. The bus gives 24.6 MB/s at most. Whether the port, read word by word, keeps up is not known.

**After 50 MHz** come 1.8 V and UHS-I: up to 50 or 104 MB/s, but with CMD11 in the start, the supply of the lines switched by a GPIO, tuning, the delay line, and a real power cycle as the only way back.
The port would hardly keep up, so DMA comes first (inferred).
