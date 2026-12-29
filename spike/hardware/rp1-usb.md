# RP1's USB host controllers: reference sheet

What M13's work on the Pi 500+ is written from. Facts only, in our own words. As
for M11, whoever writes the driver reads this sheet and the public
specifications, and does not open the Linux sources.

Sources, named in brackets:

- [tree] `aarch64/lib/bcm2712-rpi-500.dtb`
- [rp1] RP1 Peripherals datasheet, RP-008370-DS
- [xhci] Intel's eXtensible Host Controller Interface specification, 1.2
- [linux] Raspberry Pi's Linux 6.18.70 (ba32401): `usb/dwc3`, `usb/host/xhci-*`,
  `pinctrl-rp1`, `clk-rp1`. Synopsys publishes no manual for the core, so its
  own registers are known from working code only.
- [bring-up] `pi500plus-bringup.md`

Section 6 is what the board reported in T1 of M13; the rest comes from the sources.

## 1. The controllers

- Two, alike: Synopsys `dwc_usb3` 3.30b, host only, and xHCI 1.1 by what the
  cores say of themselves (section 6). Each has two USB 2
  ports, one SuperSpeed port, 64 device slots and four interrupt vectors
  [rp1 5]. A USB 3 socket is one of each kind of port.
- They are not PCI functions of their own, but blocks in RP1's BAR1 [rp1 5.1]:

| | Registers | From BAR1 | Interrupt sources | First one's INTID |
|---|---|---|---|---|
| usbhost0 | RP1 0x4020_0000, 1 MiB | 0x20_0000 | 31 to 34 | 191 |
| usbhost1 | RP1 0x4030_0000, 1 MiB | 0x30_0000 | 36 to 39 | 196 |

- The tree names one source for each, 31 and 36, and calls them **rising edges**
  (flags cell 1) [tree]. The datasheet agrees: these are the only true edges in
  RP1 [rp1 6.2]. So they need no IACK_EN and no IACK.
- xHCI's registers start at offset 0. The core's own are at 0xc100 to 0xc6ff [linux].

## 2. The core's own registers [linux]

| Offset | Name | Bits |
|---|---|---|
| 0xc104 | GSBUSCFG1 | 11:8 outstanding bus requests, less one |
| 0xc110 | GCTL | 13:12 role, 1 is host; 5:4 shortened timers for simulation, must be 0; 3 no scrambling, must be 0; 0 no clock gating |
| 0xc11c | GUCTL1 | 19 enhanced NAK handling at full speed; 17 no park mode at SuperSpeed; 15 no park mode at full and low speed |
| 0xc120 | GSNPSID | the core and its version; 0x5533_330a or 0x5533_330b is expected |
| 0xc200 + 4n | GUSB2PHYCFG, USB 2 port n | 6 let the PHY suspend |
| 0xc2c0 + 4n | GUSB3PIPECTL, SuperSpeed port n | 28 no receiver detection in P3; 17 let the PHY suspend |

What the tree asks for, and what it becomes [tree] [linux]:

| Property | Setting |
|---|---|
| `dr_mode = "host"` | GCTL 13:12 = 1 |
| `snps,axi-pipe-limit = 8` | GSBUSCFG1 11:8 = 7 |
| `snps,enhanced-nak-fs-quirk` | GUCTL1 bit 19. The built-in keyboard is a full speed device |
| `snps,parkmode-disable-ss-quirk`, `-fsls-quirk` | GUCTL1 bits 17 and 15 |
| `snps,dis_rxdet_inp3_quirk` | GUSB3PIPECTL bit 28 |
| `snps,tx-thr-num-pkt`, `snps,tx-max-burst` | SuperSpeed transmit only; not needed |

**Order.** PHY registers with both suspend bits 0; GCTL; GSBUSCFG1; GUCTL1; the
role; power off on every root port, so that the reset doesn't make it glitch;
then xHCI's own reset and start [xhci 4.2]. The power is written while the controller is
halted, which xHCI 5.4.8 tells software not to do; Linux does it on this core. Linux allows the PHYs to suspend
again once the controller runs. That only saves power.

No soft reset of the core and no PHY set-up is needed for a host-only core.

**64-bit registers are written as two 32-bit words, and for ERSTBA the high word
goes first.** This core reads the event ring's segment table when the low word
is written [linux]. Writing the high word first is right on every controller, as
ERSTSZ is set before.

## 3. Clocks, pins and power

- Linux sets no clock for the controllers: `clk-rp1` knows registers for a
  microframe and a suspend clock for each and leaves them alone [linux]. They run
  when r9 starts, as the firmware has used the controllers (section 6).
- The sockets' 5 V: GPIO 42 is VBUS_EN and GPIO 43 the overcurrent input, both at
  function `vbus1`, which is number 2 [tree] [linux]. Then the port power bit of
  xHCI's PORTSC drives the pin. The firmware leaves GPIO 42 at another function, so r9
  must set the pins.
- **r9's reset of the PCIe link doesn't reset what is in RP1**: after it the controllers
  still ran and the pins had their functions (section 6). So bus mastering must stay off until
  every controller has been stopped, or it can write to the firmware's old buffers.
- GPIO 34 to 53 are bank 2, whose registers are not where M11's sheet has bank
  0's. From BAR1 [linux]:

| | Control | Pad |
|---|---|---|
| GPIO n, 34 to 53 | 0xd_8004 + 8(n - 34) | 0xf_8004 + 4(n - 34) |
| 42 | 0xd_8044 | 0xf_8024 |
| 43 | 0xd_804c | 0xf_8028 |

  The bits are those in M11's sheet. Linux turns both pads' input and output on
  and clears the output overrides. **It leaves the pulls as they are**: the tree says nothing of
  them, where UART0's pin 14 has an explicit `bias-disable`. GPIO 43 is an input that turns
  the ports' power off, so it must not be left floating by us.
- The datasheet's address map has `usbhost0_cfg` at 0x4016_0000, `usbhost1_cfg` at 0x4016_4000 and
  `vbusctrl` at 0x4017_0000, and describes none [rp1]. r9 leaves them alone. If power doesn't
  reach the sockets, `vbusctrl` is the first suspect.
- Whether the built-in keyboard's power hangs on VBUS_EN too isn't known.

## 4. DMA

- **The address RP1 uses for memory at CPU x is 0x10_0000_0000 + x**, for memory below 64 GiB.
  That is the first entry of RP1's `dma-ranges` that covers it [tree]. It leaves RP1 as the same
  PCI address, since RP1 maps its addresses below 512 GiB straight to PCI [rp1, table 1], and
  arrives through the root complex's one window to memory, PCI 0x10_0000_0000 to CPU 0 (seen on
  the board, `bcm2712-pcie.md`). The driver works it out from the two `dma-ranges`, and refuses
  memory outside them.
- The tree has a later entry that gives x itself. By the datasheet that would leave as PCI x,
  where no window to memory is, so it isn't used. An earlier version of this sheet had it as
  the address to use. DCBAAP as the firmware leaves it would show which one the firmware takes;
  T4b can print it.
- **It is not coherent.** Neither RP1's nodes nor the root complex above has
  `dma-coherent` [tree]. That answers the question M11 left open. So rings,
  contexts and buffers are uncached normal memory, as the framebuffer is.
- RP1's command bit 2 must be on. `rp1.rs` sets it with the first interrupt
  source and **clears it with the last**, which would stop USB's DMA too.
- There is no IOMMU: a wrong address in a ring writes anywhere in memory.
- A message is sent after the event it is for. Both are writes on one PCIe
  traffic class, so they stay in order on the link, if RP1's fabric keeps them so.
  A read of a register of the controller at the start of the handler pushes
  ahead of it what was written before.

## 5. The built-in keyboard

- An RP2040 with QMK, at full speed, on one of RP1's four USB 2 ports, 2e8a:0011
  [bring-up]. It is on port 2 of the second controller, most likely with no hub
  in between (section 6).
- Raspberry Pi's published source for the Pi 500's (`raspberrypi/vial-qmk`,
  `keyboards/rpi/pi500`) turns on N-key rollover, mouse keys, media keys and a
  debug console. So expect **several HID interfaces**, of which one is a boot
  keyboard, and a mouse among them. The 500+'s own source was not found.
- Its reset is GPIO 21 of the SoC's `gio` block (not RP1's), KEYB_RUN: low holds it
  in reset. Raspberry Pi's updater drives it low and then leaves it high
  [bring-up]. The tree gives it only a name. The keyboard scans keys while the
  machine is off, so it is expected to be running.
- It exists with ANSI, ISO and JIS layouts. The keys send the same usages, so the
  layout is ours to choose. HID's country code is seldom set.

## 6. What the board reports

A Pi 500+ (board revision 0xe04190, RP1 chip 0x20001927), netbooted, with nothing in its USB sockets.

First boot, which stopped before the ports were read:
- Both cores answer with 0x5533_330b, with the clocks as they are when r9 starts.
- **The firmware uses USB before it starts us, and leaves both controllers running.** They
  have to be stopped before their reset.
- Pads before r9 touches them: GPIO 42 0x56 (pull down), GPIO 43 0x5a (pull up). Function: GPIO 43
  is at 2 already, GPIO 42 at 5, which r9 changes to 2.
- The PHYs, the same for both controllers: USB 2 0x4010_2540 twice, SuperSpeed 0x110e_0002.
- No bus error is pending after the accesses.
- That boot let RP1 at memory later on, for the UART's messages, with both controllers still
  running. Its self-test passed; whether they wrote anywhere isn't known.

Second boot, which read both controllers, stopped them, reset them and read their ports:
- **The built-in keyboard is on port 2 of the second controller, 0x1f_0030_0000.** The firmware
  leaves that port connected and enabled at full speed (PORTSC 0x0020_0603). After r9's reset it
  is connected again (0x0002_06e1). That it is the keyboard, and no hub, follows from its speed
  and from the empty sockets; T7 reads its descriptors and settles it.
- The other three USB 2 ports have nothing connected (0x0000_02a0).
- Both controllers: HCIVERSION 0x0110, 64 slots, 4 interrupters, 3 ports, contexts of 64
  bytes, pages of 4096 bytes, 2 scratchpad buffers, port power switches. Ports 1 and 2 are
  USB 2, port 3 is SuperSpeed.
- The firmware leaves USBCMD 0x0000_000d and CONFIG 0x1f in both, so interrupts are on too. Both
  stopped when asked, and the whole self-test passed after it.
- After the reset the PHYs are at 0x4010_2500 and 0x110c_0002.

Third boot, the same kernel, with a mouse in one of the sockets:
- **The mouse is on port 1 of the first controller, 0x1f_0020_0000**, at full speed: PORTSC
  0x0020_0603 from the firmware, 0x0002_06e1 after r9's reset. It was in the third USB socket
  from the left, looking at the back of the machine. The other sockets haven't been tried.
- The keyboard is where it was, and the other two USB 2 ports are empty. So the two devices are on
  different controllers, and r9 has to drive both.

Fourth boot, on T4a's code (5a18c28), with the mouse still in its socket:
- **Edges without IACK work** for both controllers' sources, 31 and 36, raised by hand with TEST: one
  by itself, and one from inside the handler.
- **RP1 keeps an edge that comes while the vector is masked**, and sends its message once that is
  unmasked.
- The memory for a device was at CPU 0x160_0000, which the driver would call 0x10_0160_0000. No
  device has used such an address yet.
- The board can be reset from the host while r9 runs: `netboot --reboot` sends the reset keys.

Boot of T4b (bced90a), 2026-12-29, with the mouse in the same socket: `netboot: ok`.

- The firmware left both controllers running, with dcbaap 0x3b014000 and 0x3b114000. r9 stopped and
  reset them.
- Both: xHCI 1.10, 64 slots, 3 ports. Their memory was at 0x10015fb000 and 0x1001601000, as the
  device sees it, 0x6000 bytes each.
- 10000 commands on each controller, each ended by an interrupt, 0 found late, in 55 ms. So the
  edge interrupts, the uncached memory and the inbound window work.
- After `halt` both controllers said that they had halted.
- Transfers were not tried: this kernel has none.

Boot of `spike/m14-play` (27d02bc), 2026-12-29, the first with transfers and `usbd`. The descriptors
are in `lib/usb/src/tests/board.rs`, but for the mouse's device descriptor.

- 10000 commands on each controller again, 0 found late, 56 ms. Control transfers work: `usbd -v`
  read all descriptors of both devices without an error.
- **The built-in keyboard is a device by itself, 2e8a:0011, with no hub**, on port 2 of the second
  controller. Interface 0 has keys in the boot protocol, in packets of 8 bytes. Interface 1 has
  system keys (report 3), media keys (report 4) and a bit for each key (report 6), in packets of 32
  bytes; report 6 fills one.
- The mouse is 1e7d:2e22, on port 1 of the first. Interface 0 has buttons, 16-bit movement and a
  wheel in report 1, which fills a packet of 8 bytes. Interface 1 is a keyboard in the boot protocol.
- **The built-in keyboard works in Doom**: Graham played it, and says that the keys are fine, asked
  about running, turning and firing together and about keys that stick. Not tried yet: repeat, the
  shell, the mouse. Which of its two
  interfaces the keyboard types on isn't known.

Twenty boots of `spike/usb` (da810cb) by remote reset, 2026-12-29: all passed `pi500.txt`.

- The keyboard and the mouse were found in each. On both controllers all 10000 commands ended by an
  interrupt, 0 found late, 56 ms.
- r9 said `rp1 is kept from memory` at each of the 19 resets of a kernel with this driver.

By hand, on `spike/m14-smp` (223623e) with four CPUs, 2026-12-29:

- Typed at the built-in keyboard and compared on the serial console: all letters with and without
  Shift, the digits, and the characters of the UK layout, among them £ " @ # ~ \\ | ¬ `. All right.
  Repeat, Backspace and ^C work. So does AltGr+4 for €.
- A second mouse, 093a:2510, at **low speed**: endpoint 0 has packets of 8 bytes, and its interrupt
  endpoint 4, every 10 ms. Movement, three buttons and the wheel both ways work, over 1766 messages.
- **Plugged in by hand it often fails** with "crc/timeout": once it had no address after three tries,
  and twice it had one and then stopped answering. Left in its socket, `usbd` set it up 15 times out
  of 15. The plug's bounce is suspected, but was not seen directly.
- `usbd` now resets the port of a device that is silent (`spike/m13-t9-replug`). The mouse went silent
  3 times in about 10 plugs with it, and came back by itself each time.
- The sockets, looking at the back: the left one is port 2 of the first controller, the one in the
  middle port 1 of the second, and the right one port 1 of the first. The mouse works in all three.

By hand, on `spike/m13-t10-hubs` (c471c0f, external hubs) with `r9-spike1` (55218a1), 2026-12-29, without a hub:

- Letters, digits and ! " £ $ { } [ ] typed at the built-in keyboard arrived as typed, also while the mouse was plugged.
- The low speed mouse was unplugged five times. It moved again each time; twice it had gone silent and was reset. Three buttons and
  the wheel both ways, 533 messages.
- 10000 commands on each controller, each by an interrupt, 0 late, 55 ms.
- No hub was tried: the one at hand has a USB-C plug, which the board has no socket for.

`r9-spike1` (3a28a25, all of T10 and the changes for read-only disks) by remote reset, the slot empty, 2026-12-29: passed `pi500.txt`. The keyboard
and the low speed mouse were found, 10000 commands on each controller, 0 late, 55 ms, and both controllers halted for the end.
