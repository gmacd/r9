# SD cards and their host controller

Taken on 2026-12-28 from the SD Association's *Physical Layer Simplified Specification*
9.10 (P) and *SD Host Controller Simplified Specification* 4.20 (H), which Graham
downloaded, and Broadcom's *BCM2835 ARM Peripherals* (B). Numbers after a letter are
sections. The documents are not in the repository. The driver is checked against this sheet,
not against memory.

## Registers of the controller (H 2.2)

| Offset | Bytes | Register |
|---|---|---|
| 04 | 2 | block size, bits 11:0 |
| 06 | 2 | block count |
| 08 | 4 | argument |
| 0C | 2 | transfer mode |
| 0E | 2 | command; writing its upper byte issues it |
| 10 | 16 | response |
| 20 | 4 | buffer data port |
| 24 | 4 | present state |
| 28, 29 | 1, 1 | host control 1, power control |
| 2C | 2 | clock control |
| 2E, 2F | 1, 1 | timeout control, software reset |
| 30, 32 | 2, 2 | normal and error interrupt status |
| 34, 36 | 2, 2 | status enable |
| 38, 3A | 2, 2 | signal enable |
| 40 | 8 | capabilities |

B 5 says that the older Broadcom controller takes only accesses of 32 bits. No document at hand
says it of EMMC2, so the driver uses 32 bits everywhere, which H allows. Pairs that share a word
are written together: transfer mode with command, block size with block count.

- **Transfer mode:** 0 DMA, 1 block count enable, 3:2 auto command (01 is CMD12 after the last
  block), 4 read, 5 multiple blocks. **Command:** 1:0 response (0 none, 1 of 136 bits, 2 of 48,
  3 of 48 with busy), 3 check CRC, 4 check index, 5 data, 13:8 index.
- **Response:** 48-bit ones give bits 39:8 in the first word. Of 136 bits, bits 127:8 are at
  119:0 of the register, so a field of the CSD is 8 bits lower there. The answer to an automatic
  CMD12 is in the last word, at 1C (H 2.2.7).
- **Present state:** 0 command inhibit, 1 inhibit of the data lines, 10 buffer write enable, 11
  buffer read enable, 16 card inserted, 19 write enabled by the switch.
- **Host control 1:** 1 four data lines. **Power:** 0 on, 3:1 voltage, 111 is 3.3 V.
- **Clock:** 0 internal enable, 1 internal stable, 2 clock to the card, 15:8 and 7:6 the low
  and high bits of N. The card's clock is the base clock over 2N, or the base clock when N is 0.
- **Reset:** 0 all, 1 command line, 2 data lines. The controller clears a bit when it is done.
- **Normal status**, cleared by writing 1: 0 command complete, 1 transfer complete, 4 buffer
  write ready, 5 buffer read ready, 6 inserted, 7 removed, 15 any error (read only).
- **Error status:** 0 command timeout, 1 command CRC, 2 command end bit, 3 index, 4 data
  timeout, 5 data CRC, 6 data end bit, 8 auto command.
- **Capabilities:** 15:8 base clock in MHz; when that is 0 another source must say it.

## Sequences of the controller (H 3)

- **Clock (3.2.1):** set N and the internal enable, wait for stable, 150 ms at most, then give the
  card the clock. N changes only while the card has no clock.
- **Transfer without DMA (3.7.2.1):** block size and count, argument, mode and command; wait
  for command complete and clear it; for each block wait for buffer ready, clear that, and move
  the block through the data port; wait for transfer complete and clear it.
- **Error (3.10.1):** for bits 3:0 reset the command line, for 6:4 the data lines, wait for each
  reset to clear, clear the status, then send CMD12 as an abort. CMD13 must say `tran` then,
  and else both are sent once more (3.8.1).

## The card (P 4)

| Command | Argument | Response | |
|---|---|---|---|
| CMD0 | 0 | none | idle |
| CMD8 | 1AA: 3.3 V and a pattern | R7, the same again | no answer from version 1 cards |
| CMD55 | RCA in 31:16 | R1 | the next is an application command |
| ACMD41 | 30 HCS, 23:8 voltages | R3: 31 ready, 30 CCS | no CRC or index to check |
| CMD2 | 0 | R2, the CID | |
| CMD3 | 0 | R6: RCA in 31:16 | |
| CMD9 | RCA | R2, the CSD | |
| CMD7 | RCA | R1 with busy | selects the card |
| ACMD6 | 2 | R1 | four data lines |
| CMD16 | 512 | R1 | for a card without CCS |
| CMD13 | RCA | R1 | the status |
| CMD17, 18 | address | R1 | read one, many |
| CMD24, 25 | address | R1 | write one, many |
| CMD12 | 0 | R1 with busy | ends many |

- **Start:** CMD0, CMD8, ACMD41 until ready, for more than one second if need be and with the same argument each
  time, CMD2, CMD3, CMD9, CMD7, ACMD6 (4.2.3). HCS is 0 when CMD8 was not answered. The clock is
  400 kHz at most until the card is identified, then 25 MHz (H 2.2.15).
- **Address:** a block of 512 bytes with CCS, a byte without (4.7.4).
- **Size:** CSD version, bits 127:126. Version 1 (value 1): `(C_SIZE + 1) * 1024` blocks of 512
  bytes, C_SIZE in 69:48. Version 0: `(C_SIZE + 1) << (C_SIZE_MULT + 2)` blocks of `1 <<
  READ_BL_LEN` bytes, in 73:62, 49:47 and 83:80 (5.3).
- **Write protected:** CSD bits 13 (for good), 12, and 9 (until it loses power).
- **Status, R1:** errors are 31:26, 24:19, 16, 15 and 3; 12:9 the state, in which 4 is `tran` and 7
  `prg`; 8 ready for data (4.10.1). Most errors are told once: those of a transfer of many blocks in the
  answer to the CMD12 that ends it, and not in the next status. A read of the last block may
  say 31, out of range, for nothing (4.3.3), in that answer or the next one (H 3.7.1.2).
- **Times:** 100 ms for a read, 250 ms for a write, 500 ms on larger cards (4.6.2).
- **Lasting:** a card's cache is off until the host enables it (4.17, table 5-30). Without it,
  what was written stays once the card is no longer busy.

## The Pi 4

- The device tree has `brcm,bcm2711-emmc2` at `emmc2bus/emmc2@7e340000`, 0x100 bytes, SPI 126, high
  level. `broken-cd`: the card detect can't be used. Its bus has `dma-ranges` that start at
  bus address 0xc0000000.
- `soc/mmcnr@7e300000`, `brcm,bcm2835-sdhci`, is a standard controller too, on the same interrupt.
  The board has its radio there.
- QEMU 10.2.1's `raspi4b` has both, version 3, but has its card on the one at 7e300000. Seen by
  setting the functions of GPIO 48 to 53 and the word at 7e2000d0: function 4 takes the card to the
  old host at 7e202000, and nothing takes it to EMMC2.
  Its clock manager says that `emmc2` has 0 Hz, so the capabilities or a default must give the
  base clock.
- The Pi 500+ has another standard controller (`hardware/pi500plus-bringup.md`,
  `milestones/M12.md`).
