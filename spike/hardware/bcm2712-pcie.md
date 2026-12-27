# BCM2712 PCIe and RP1: reference sheet

What M11's driver is written from. Facts only, in our own words: where things
are, what the bits mean, and the order that is required. The rules on sources
are in `../milestones/M11.md`.

Sources, named in brackets:

- [tree] `aarch64/lib/bcm2712-rpi-500.dtb`
- [rp1] RP1 Peripherals datasheet, build 2023-11-07
- [pcie] the PCI Express Base Specification's standard registers
- [linux] Linux 7.2-rc2's drivers `pcie-brcmstb`, `irq-bcm2712-mip`,
  `reset-brcmstb`, `reset-brcmstb-rescal`, `rp1_pci`, `clk-rp1`. Broadcom
  publishes no manual, so these facts are observations of working code.
- [board] seen on the Pi 500+

All registers are 32 bits wide and little-endian. Offsets are in bytes.

## 1. Root complex

Node `brcm,bcm2712-pcie`. The one RP1 is behind is at 0x10_0012_0000, length
0x9310, and is the only enabled one in the stock tree [tree]. The firmware also
enables another in the tree it hands over, probably the NVMe drive's, and that
one comes first and has no link [board]. So look for the one RP1 is below, not
the first enabled one.

### Status and control [linux]

| Offset | Name here | Bits |
|---|---|---|
| 0x4008 | MISC_CTRL | 7 completions on 64-byte boundaries; 10 completions sized by max payload; 12 inbound access on; 13 a failed config read returns all ones, not a fault; 21:20 burst size, 2 for 512 bytes; 31:27 size code of the memory behind inbound window 2, coded as for the windows, so 21 for 64 GiB |
| 0x4064 | PCIE_CTRL | 2 PERST#, active low: 0 holds the device in reset, 1 releases it |
| 0x4068 | PCIE_STATUS | 7 is a root port; 5 data link active; 4 PHY link up |
| 0x406c | REVISION | hardware revision |
| 0x4304 | HARD_DEBUG | 27 powers the SerDes down; 1 and 21 choose the CLKREQ# mode, both 0 is no power saving, reference clock always on |

**The link is up when bits 5 and 4 of PCIE_STATUS are both 1.** Touching config
space or a window of the device while it is down faults the CPU.

### Config space

- The root complex's own config space is at offset 0 of its registers.
  Its PCI Express capability is at 0xac, so link status is the top half of the
  word at 0xac + 0x10: bits 19:16 speed (2 is 5 GT/s), 25:20 width
  [linux] [pcie].
- The device's: write `bus << 20 | device << 15 | function << 12` to 0x9000,
  then read or write at 0x8000 + register, for registers 0 to 0xfff [linux].
  RP1 is bus 1, device 0, function 0. Nothing else may use 0x9000 in between.
- The root port forwards to bus 1 only if its bus number register, 0x18, says
  so: primary in 7:0, secondary in 15:8, subordinate in 23:16 [pcie]. The
  firmware leaves all three 0, though its memory window works [board].

### Root port registers that forward memory [pcie]

In the root complex's own config space, as in any PCI bridge:

| Offset | Bits |
|---|---|
| 0x04 | 1 forward memory accesses down; 2 forward the device's accesses up. The top half is status: a 1 written there clears a bit, so write 0 |
| 0x20 | memory range passed down: 15:4 first MiB, 31:20 last MiB, inclusive, below 4 GiB |

Whether this root port obeys them isn't known: the firmware's window works, and
T2 didn't read them.

### Outbound windows, CPU to PCI [linux]

Four, n from 0 to 3. An address is split at 1 MiB: `mb = address >> 20`.

| Offset | Contents |
|---|---|
| 0x400c + 8n | PCI address, low 32 bits |
| 0x4010 + 8n | PCI address, high 32 bits |
| 0x4070 + 4n | 15:4 first CPU `mb`, low 12 bits; 31:20 last CPU `mb`, low 12 bits |
| 0x4080 + 8n | 7:0 first CPU `mb` >> 12 |
| 0x4084 + 8n | 7:0 last CPU `mb` >> 12 |

The last address is inclusive. What the firmware left, as `--header-uart` sets
it up [board]:

| n | PCI low | PCI high | base/limit | base high | limit high |
|---|---|---|---|---|---|
| 0 | 0x8000_0000 | 0 | 0x3ff0_0000 | 0x1c | 0x1c |
| 1 to 3 | 0 | 0 | 0x10 | 0 | 0 |

So window 0 is CPU 0x1c_0000_0000 to 0x1c_3fff_ffff. The others are closed:
their first address is above their last.

### Inbound windows, PCI to CPU [linux]

Ten, numbered from 1. Each has a PCI side and a CPU side.

| Window | PCI side, low then high | CPU side, low then high |
|---|---|---|
| 1 to 3 | 0x402c + 8(n - 1) | 0x40ac + 8(n - 1) |
| 4 to 10 | 0x40d4 + 8(n - 4) | 0x410c + 8(n - 4) |

- PCI side, low word: address in the high bits, size code in 4:0.
- Size code: 0 is off; for 4 KiB to 32 KiB, log2(size) - 12 + 0x1c; for 64 KiB
  to 64 GiB, log2(size) - 15. The size is a power of two.
- CPU side, low word: address bits 31:12, and bit 0 turns the window on.

The three the tree asks for have size codes 7 (4 MiB), 21 (64 GiB) and 0x1c
(4 KiB).

### Other set-up registers, for T4 and T6 [linux]

| Offset | What |
|---|---|
| 0x0188 | 3:2 byte order of inbound window 2; 0 is little-endian |
| 0x043c | 23:0 class code; 0x060400 makes it a PCI bridge |
| 0x04dc | link capability: 3:0 top speed, 8:4 width, 10 offers L0s, which the tree's `aspm-no-l0s` forbids |
| 0x1100 | MDIO address: 15:0 register, 19:16 port, 20 is 1 to read; read it back after writing it |
| 0x1104 | MDIO write data; set bit 31, which clears when it is done |
| 0x1108 | MDIO read data; bit 31 is set when it is there |
| 0x1804 | bit 3, set when the width in 0x04dc is changed |
| 0x184c | 7:0 power management clock period in ns; 0x12 for 54 MHz |

### Bringing the link up from reset, for T6 [linux]

1. Rescal, `pcie_rescal` in the tree, at 0x10_0011_9500: set bit 0 at offset 0,
   wait up to 1 ms for bit 0 at offset 8, clear bit 0 at offset 0. The bridge is
   out of reset while this runs.
2. Bridge reset, line 44 of `bcm_reset`, at 0x10_0150_4318: lines come 32 to a
   bank, banks are 0x18 apart, and in each a 1 written at offset 0 asserts, at 4
   releases, and one read at 8 says it is asserted. So bit 12 at 0x18, wait
   100 us, bit 12 at 0x1c. Zeros written change nothing.
3. Clear bit 27 of HARD_DEBUG, wait 100 us.
4. MISC_CTRL: set bits 7, 10, 12, 13, burst size 2, and the memory's size code.
   The firmware leaves 0xa800_3000, which is without bits 7 and 10 and has burst
   size 0 [board].
5. Inbound windows, link capability, class code, outbound windows, byte order.
   The link capability is for 5 GT/s and 4 lanes, by `max-link-speed` and
   `num-lanes`; the root port's link control 2, at 0xac + 0x30, has the same speed
   in bits 3:0, and its top half is status.
6. The PHY's clock, for the board's 54 MHz crystal, by MDIO to port 0:
   register 0x1f = 0x1600, then 0x16 = 0x50b9, 0x17 = 0xbda1, 0x18 = 0x0094,
   0x19 = 0x97b4, 0x1b = 0x5030, 0x1c = 0x5030, 0x1e = 0x0007. Wait 100 us, then
   write the clock period.
7. Release PERST#. Wait 100 ms, then up to 100 ms more for the link.
8. Set the CLKREQ# mode.

The controller starts with PERST# asserted after its bridge reset, so Linux
doesn't assert it on this chip [linux]. The firmware's default, without
`pciex4_reset=0`, is to reset this root complex before it starts the kernel, and
Linux brings RP1 back from that.

A device may answer config reads with a retry for up to 1 s after its reset. A
read of the ID then gives vendor 0x0001, or all ones [pcie].

## 2. RP1 as a PCI device

- Vendor 0x1de4, device 0x0001 [bring-up notes].
- Three 32-bit, non-prefetchable BARs [rp1 6]. BAR1 is the peripherals: RP1
  address 0x4000_0000 + x is at BAR1 + x. BAR2 is the shared SRAM [rp1 2.3.1].
- The tree puts BAR1 at PCI 0 and BAR2 at PCI 0x40_0000 [tree]. The firmware
  puts them elsewhere, inside its window 0.
- **Moving a BAR** [pcie]. Turn off command bit 1 first, so that the device
  answers nowhere. For its size, write all ones, read back, clear bits 3:0,
  invert and add 1; a result of 0 means there is no such BAR. A BAR's address
  is a multiple of its size. Then turn bit 1 on again.
- Command bit 2 lets the device start accesses of its own: DMA and MSI-X
  messages. While it is off the device can't write to memory.
- MSI-X is standard: capability 0x11, table size in bits 26:16 of its first
  word, less one; its second word is the table's offset, with the BAR number
  in 2:0. A table entry is four words: address low, address high, data, and a
  word whose bit 0 masks it. Bit 31 of the capability's first word enables
  MSI-X and bit 30 masks every vector [pcie].

## 3. Interrupts

RP1 source n → MSI-X vector n → a write of n to PCI 0xff_ffff_f000 → MIP0 →
GIC SPI 128 + n, INTID 160 + n, edge [tree] [linux].

UART0 is source 25, level, so INTID 185.

**RP1's configuration registers** are at BAR1 + 0x10_8000 [rp1 6.1, 6.2]. Source
n's is at 0x008 + 4n:

| Bit | Name | |
|---|---|---|
| 0 | ENABLE | |
| 1 | TEST | ORed with the source, to raise it by hand |
| 2 | IACK | write 1 to look at the source again; clears itself |
| 3 | IACK_EN | needed for a level source: no second message is sent until IACK |

With IACK_EN, a source is masked when it raises its message, and IACK unmasks it.
If the source is still raised at that moment, a new message follows, so nothing is
missed [rp1 6.2]. To enable a level source: set IACK_EN, then ENABLE, then IACK
[linux]. Only 61 of the sources have an MSI-X vector [board].

Writing to an offset plus 0x800 sets the bits written, plus 0xc00 clears them
[linux]. The raw state of sources 31:0 is at 0x108 and 63:32 at 0x10c [rp1].

**MIP0**, at 0x10_0013_0000 [tree]. Each has a low word for 31:0, and a high word
0x10 further on for 63:32 [linux]:

| Offset | What |
|---|---|
| 0x00 | raise |
| 0x10 | clear |
| 0x20 | host configuration: 1 is edge |
| 0x40 | host mask: 1 is masked |
| 0x60 | the firmware processor's mask: 1 is masked |
| 0x80 | host status |

Raise and clear are one word apart, so for those two the high word isn't known.
Linux unmasks all 64 for the host, masks all for the firmware's processor and sets
all to edge, once. It never writes raise or clear, and masks in the GIC [linux].

In the tree, `reg` entry 1 is the message address, and `msi-ranges` is the GIC, a
type, the first SPI, the flags and the count [tree]. A message's data is the MIP's
interrupt number, which for MIP0 is the vector's.

**Order.** MISC_CTRL bit 12 and the MIP's inbound window, then RP1's command bit 2,
then the MSI-X entry, then MSI-X on, then the source.

**GICD_ICFGR**, at 0xc00 + 4(ID / 16), has two bits for each interrupt. The upper
one is 1 for edge, and changes only while the interrupt is disabled
(IHI 0048B.b, 4.3.13).

**The GIC.** A Non-secure read of the priority of an interrupt in Group 0 gives
0, and a write does nothing (IHI 0048B.b). `gic::init` gives every interrupt
priority 0xa0, so one that then reads 0 isn't ours to use.

## 4. UART0's clock and pins

Offsets from BAR1.

| Offset | What |
|---|---|
| 0x0 | chip ID, 0x2000_1927 [bring-up notes] |
| 0x1_8054 | clk_uart control: 11 on; 9:5 source, 0 system PLL, 1 video PLL, 2 the 50 MHz crystal [linux] |
| 0x1_8058 | clk_uart divisor, 8 bits [linux] |
| 0x3_0024, 0x3_0028 | the UART's baud rate divisors, whole and 64ths (Arm DDI 0183) |
| 0xd_0004 + 8n | GPIO n control: 4:0 function; 14 and 15 are UART0's at function 4 [rp1 3.1, Table 4]; 13:12 output override and 15:14 output enable override, both 0 to leave them to the function [linux] |
| 0xf_0004 + 4n | GPIO n pad: 7 output off; 6 input on; 5:4 drive strength; 3 pull up; 2 pull down; 1 Schmitt trigger; 0 fast slew. At reset, output is off and input is off [rp1 3.1.4] |

The tree wants no pull on GPIO 14, the transmit pin, and a pull up on 15, the
receive pin. The crystal is a fixed clock of 50 MHz in the tree [tree].

To set clk_uart: enable off, divisor 1, source 2, enable on. Linux changes the
source without turning the clock off [linux]; off first is the careful order.

The PL011's baud rate divisors take effect at the next write of its line control
register, and are to be changed only while the UART is disabled (Arm DDI 0183).

The UART's clock is 115200 x 16 x (whole + 64ths / 64), so the divisors the
firmware left tell the rate: 26 and 3 for 48 MHz, 27 and 8 for 50 MHz.

## 5. What the board reports

On 2026-12-27, with `--header-uart` (`enable_rp1_uart=1`, `pciex4_reset=0`):

```
pcie: root complex at 0x1000120000
pcie: outbound 0: cpu 0x1c00000000 to pci 0x80000000, size 0x40000000
pcie: inbound 2: pci 0x3b000000 to cpu 0x3b000000, size 0x800000
pcie: link: up, speed 2, width 4, status 0x0003e0b0
pcie: buses: primary 0, secondary 0, subordinate 0
pcie: device: the root port doesn't forward to the device
pcie: rp1: peripherals at pci 0x80000000
pcie: rp1: chip 0x20001927
pcie: uart0: clock 0x10000840, source 2, divisor 0x1
pcie: uart0: baud divisors 27 8, 49996800 Hz if at 115200 baud
pcie: gpio 14: function 4, control 0x00000084
pcie: gpio 15: function 4, control 0x00000084
pcie: rp1 interrupt 25: configuration 0x00000000
pcie: mip0: edge 0x0000000000000000
pcie: mip0: masked 0x0000000000000000
pcie: mip0: masked for the firmware 0x0000000000000000
pcie: gic: interrupt 185 priority 0xa0
pcie: gic: 64 of the mip's 64 interrupts are ours
```

- **RP1's config space can't be read yet**, as the bus numbers are 0. Its IDs,
  BARs and MSI-X capability are still to be seen. Setting the numbers is a
  write, so it falls to T4.
- **One inbound window is open**, 8 MiB of memory at 0x3b00_0000. RP1 can reach
  neither the MIP nor the rest of memory until T4 opens the tree's windows.
- **The UART's clock is 50 MHz**, straight from the crystal. The baud rate
  divisors and the clock's source agree.
- UART0's pins are set. Its interrupt is off, and the MIP is set to level and
  masks nothing. All 64 of the MIP's interrupts are ours.

After T4, on the same day, with the stock tree:

```
pcie: link: speed 2, width 4
pcie: device: 1de4:0001
pcie: bar 0: pci 0x410000, size 0x4000
pcie: bar 1: pci 0x0, size 0x400000
pcie: bar 2: pci 0x400000, size 0x10000
pcie: msi-x: at 0xb0, 61 vectors, enabled 0, masked 0, table in bar 0 at 0x0
pcie: outbound 0: cpu 0x1f00000000 to pci 0x0, size 0x100000000
pcie: inbound 1: pci 0x0 to cpu 0x1f00000000, size 0x400000
pcie: inbound 2: pci 0x1000000000 to cpu 0x0, size 0x1000000000
pcie: inbound 3: pci 0xfffffff000 to cpu 0x1000130000, size 0x1000
pcie: rp1: chip 0x20001927
```

- RP1's three BARs are 16 KiB, 4 MiB and 64 KiB, and its MSI-X table is at the
  start of BAR0, with 61 vectors.
- The root port's command bits read back. All windows read back as written.
- **A kernel from before T4 needs the old, changed tree**, so it is no use as a
  `--fallback` for one from after.

After T5, on the same day:

- The firmware leaves MISC_CTRL at 0xa800_3000, so inbound access is already on,
  and 0x0188 at 0. T5 finds nothing to change in either.
- UART0's source reaches the GIC as interrupt 185, and IACK brings the next
  message. Without IACK only one arrives.
- RP1's raw status doesn't show TEST: it read 0x40 with source 25 raised by it.

After T6, on the same day, without either firmware setting:

- The order in section 1 brings the link up at speed 2 and width 4, and RP1
  answers after it, with the same BAR sizes and MSI-X table. It needs nothing
  loaded again.
- The clock, pads and pins in section 4 are all UART0 needs. Its second clock in
  the tree, `apb_pclk`, and RP1's own reset registers were left alone.
- The bridge's reset status, at offset 8 of its bank, follows the line.

Not known: whether the 0x4000 registers can be read while the bridge is held in
reset, and whether RP1's UART answers with its clock off. r9 does neither.
