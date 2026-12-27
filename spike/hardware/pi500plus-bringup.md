# Raspberry Pi 500+ (BCM2712) bring-up reference

Researched 2026-12-25. Source tags such as [dtsi] resolve to URLs in "Sources" at the end.
**UNCONFIRMED** = no source found. **(derived)** = worked out here from the cited source, not stated by it.
"Pi 5 log" means the source is a Pi 5 capture; no public Pi 500+ boot log was found.
No Pi 500+ was tested for this document.

## 0. Quick reference

| Item | Value | Source |
|---|---|---|
| Kernel entry | EL2h, non-secure, DAIF masked, x0 = DTB phys addr, x1-x3 = 0 | [tfa-common] [tfa-rpi5] |
| Load address | 0x80000 with no Linux Image header, 0x200000 with one; `kernel_address=` overrides | [notes] [fw2044] |
| Debug UART | UART10, PL011, 0x10_7d00_1000, 115200 8n1 | [dtsi] [uart-doc] |
| UART10 interrupt | SPI 120 on D0 silicon (this board), SPI 121 on C1 | [d0-dts] [dtsi] |
| GICD / GICC | 0x10_7fff_9000 / 0x10_7fff_a000 (GIC-400) | [dtsi] [tfa-hw] |
| Mailbox | 0x10_7c01_3880 | [dtsi] [tfa-hw] |
| RP1 peripherals | 0x1f_0000_0000 through PCIe RC2 | [dtsi] [notes] |
| RP1 xHCI 0 / 1 | 0x1f_0020_0000 / 0x1f_0030_0000 | [rp1-dtsi] (derived) |
| SD card | 0x10_00ff_f000 | [dtsi] |
| NVMe | PCIe RC1, registers at 0x10_0011_0000 | [dtsi] [pi-dtsi] |
| DTB file | `bcm2712-rpi-500.dtb`; there is no 500+ file | [dts-dir] [fw-boot] |

## 1. Boot flow

1. The SoC ROM loads the second-stage bootloader from SPI EEPROM. That bootloader contains what used to be `start.elf`, and loads the kernel itself. `start*.elf`/`fixup*.dat` on the boot media are ignored. [bootflow] [boot-doc]
2. It tries boot modes in `BOOT_ORDER` and reads `config.txt`, which **must exist** for the source to count as bootable. [eeprom-doc] [boot-doc]
3. `os_check` (default 1) looks for a compatible DTB before continuing. `os_check=0` is documented for bare metal. Supplying the right DTB also satisfies it. [boot-doc]
4. It loads the DTB, overlays and kernel, then an EL3 stub. The stub is a built-in TF-A BL31 that provides PSCI; a file named `armstub8-2712.bin` or `armstub=` replaces it. [tfa-doc] [fw2044]
5. BL31 enters the kernel.

**Kernel file.** `kernel_2712.img`, falling back to `kernel8.img`; `kernel=` overrides. [boot-doc]

**DTB file.** The 500+ has no separate DTS or DTB in the 6.12 tree or the firmware repo [dts-dir] [fw-boot]. Raspberry Pi's keyboard tool shows a 500+ reporting DT model "Raspberry Pi 500 Rev 1.0" [kbd-readme]. `bcm2712-rpi-500.dts` includes the D0 Pi 5 DTS [500-dts]. Setting `device_tree=bcm2712-rpi-500.dtb` removes the guesswork; which name the bootloader requests by default on a 500+ is **UNCONFIRMED**. Take the DTB from raspberrypi/firmware `boot/`, not mainline.

**Load address.** A headerless image goes to 512 KiB ("Move non-kernels back to 512KB") [notes]. Pi 5 logs show Linux Images loaded at offset 0x200000 [fw2044]. For headerless images an explicit `kernel_address` is honoured as given [notes]. TF-A reserves 0-0x80000 [dtsi], so never load or allocate below 0x80000.

**Linux Image header.** Not required; Circle runs on Pi 5 with a raw image and `kernel_address=0x80000` [circle-cfg]. Header format if wanted: [booting].

**gzip.** Accepted, detected by signature bytes [boot-doc]. LZ4 was added 2025-09-22 [notes].

**CPU state.** SPSR is set to EL2, SP_ELx, all exceptions masked [tfa-common]. The arm64 boot protocol requires MMU off and the image cleaned to PoC [booting]; I found no statement that the firmware guarantees this for non-Linux images, but it uses the same path. The system counter is reported as 54 MHz [tfa-plat]; read `CNTFRQ_EL0`, don't hard-code it.

### config.txt keys

| Key | Meaning here | Source |
|---|---|---|
| `kernel=` | image name | [boot-doc] |
| `kernel_address=0x80000` | pin the load address | [notes] [circle-cfg] |
| `device_tree=` | force the DTB name | [fw2044] |
| `os_check=0` | skip the DTB compatibility check | [boot-doc] |
| `arm_64bit` | ignored, 64-bit only | [boot-doc] |
| `uart_2ndstage=1` | verbose firmware log on the UART | [boot-doc] |
| `enable_uart` | defaults to 0 on 2712; `1` moves the *OS* console to GPIO 14/15 if no debug cable is detected. Leave unset | [notes] [uart-doc] |
| `enable_rp1_uart=1` | sets up RP1 UART0 on GPIO 14/15 and redirects firmware output there. Leave unset when using the debug connector | [boot-doc] [notes] |
| `pciex4_reset=0` | keeps the RP1 PCIe link configured for the kernel. Not needed since M11-T6, where r9 brings the link up | [boot-doc] |
| `framebuffer_depth=32` | see section 6 | [fw1904] |

Suggested file:
```
kernel=r9.img
kernel_address=0x80000
device_tree=bcm2712-rpi-500.dtb
os_check=0
uart_2ndstage=1
framebuffer_depth=32
```

## 2. Debug UART

- UART10 is a PL011 inside BCM2712, not behind RP1. Base 0x10_7d00_1000, matching the documented `earlycon=pl011,0x107d001000,115200n8`. [dtsi] [uart-doc]
- **Clock sources disagree.** The device tree says 9.216 MHz [dtsi], upstream TF-A 44 MHz [tfa-hw], Raspberry Pi's TF-A fork 921600*16*3 = 44.2368 MHz [rpi-tfa-hw]. The fork is built with `PL011_INHERIT_SETUP`, "Inherit the BOOT UART configuration from the VPU" [rpi-tfa-mk]. **Do the same: never write IBRD/FBRD/LCRH; just poll FR and write DR.**
- Firmware output needs `BOOT_UART=1` in the *EEPROM* config; `UART_BAUD` defaults to 115200 [eeprom-doc]. `uart_2ndstage=1` in config.txt adds the later-stage log. Whether UART10 is usable if `BOOT_UART=0` is **UNCONFIRMED**, so set it to 1.
- The bootloader never uses RX, and RX can glitch low during boot and leave junk in the FIFO. Drain RX before enabling input. [ee672]

**Connector.** 3-pin 1.0 mm JST-SH: pin 1 RX (into the Pi), pin 2 GND, pin 3 TX (out of the Pi), 3.3 V [dbg-spec]. The Raspberry Pi Debug Probe "U" port fits.

**Location.** It is on the board *inside* the case.
- A photo of the Pi 500 board (marked "Raspberry Pi 500 R4 (PVT)") shows a small cream 3-pin connector just below the 40-pin header, between the Ethernet magnetics (BOURNS chip) and RP1. No legible label. [cnx500-photo] (my reading of the photo)
- CNX reports the 500+ uses the same PCB [cnx500plus], and Core Electronics lists a "debug connector" on the 500+ [core].
- The exact position on a 500+, and that this connector carries UART10, is **UNCONFIRMED**. The official docs do say UART10 on the debug header is the default for the 500+ [uart-doc].
- Opening the case: five screws underneath, then the spudger [kbd-doc]. Mind the ribbon cable between the halves [cnx500plus]. A metal shield covers much of the board [m2-photo]; whether it hides the connector is **UNCONFIRMED**.

**Fallback without opening the case:** GPIO 14/15 (pins 8/10) on the rear header is RP1 UART0 at 0x1f_0003_0000. It needs `enable_rp1_uart=1` and `pciex4_reset=0`. [notes]

## 3. Interrupts, timers, memory, cores

**GIC.** `arm,gic-400` (GICv2): GICD 0x10_7fff_9000, GICC 0x10_7fff_a000 (0x2000), GICH 0x10_7fff_c000, GICV 0x10_7fff_e000 [dtsi]. BL31 initialises it first [rpi-tfa]; the kernel is non-secure, so bit 0 of the CTLR registers controls Group 1.

**Timer PPIs** (INTID = PPI + 16): secure phys 13 (29), **non-secure phys 14 (30)**, virtual 11 (27), hyp 10 (26). [dtsi]

**Physical map** [dtsi] [ds-dtsi]

| Range | Use |
|---|---|
| 0x0 - 0x8_0000 | TF-A, reserved |
| 0x0 upward | DRAM, 16 GB on the 500+ [kbd-doc] |
| 0x10_0000_0000 + 2 GB | SoC peripherals (`soc` bus child address 0) |
| 0x10_0010_0000, 0x10_0011_0000, 0x10_0012_0000 | PCIe RC0, RC1, RC2 registers |
| 0x18_... - 0x1b_... | RC1 (NVMe) outbound windows |
| 0x1c_... - 0x1f_... | RC2 (RP1) outbound windows |

- The memory node in the DTS is a placeholder (0x2800_0000) [5b-dts]; use the firmware-patched DTB passed in x0, including `/reserved-memory`, never the file on disk.
- Peripherals need 37-bit physical addresses, so TCR_EL1.IPS must be at least 40 bits (derived).

**Cores.** Four Cortex-A76, `enable-method = "psci"`, **SMC** conduit, PSCI 1.0 [dtsi]. `CPU_ON` is 0xC400_0003 per the PSCI spec. No spin-table. CPU IDs are 0x000, 0x100, 0x200, 0x300: the core number is in **Aff1**, not Aff0. PSCI `SYSTEM_RESET` works by watchdog [rpi-tfa-pm], which gives a remote-reboot path for netboot testing.

## 4. RP1 and the keyboard

**Reaching RP1.** RP1 is a PCIe endpoint (1de4:0001) on RC2, `pcie2`, `brcm,bcm2712-pcie`, x4 Gen 2 [dtsi] [rp1-mfd]. BAR1 is the peripheral block, BAR2 the shared SRAM [rp1-ds]. RP1-internal 0x40xx_xxxx is at BAR1 + offset, i.e. CPU 0x1f_00xx_xxxx [rp1-dtsi] [notes].

By default the firmware **resets RC2 before starting the OS**. `pciex4_reset=0` avoids writing a root-complex driver for first light. [boot-doc]

| Block | RP1 offset | Compatible |
|---|---|---|
| UART0-5 | 0x30000 + n*0x4000 | `arm,pl011-axi` |
| GPIO | 0xd0000 | `raspberrypi,rp1-gpio` |
| Ethernet | 0x100000 | `raspberrypi,rp1-gem`, `cdns,macb` |
| MSI-X config | 0x108000 [circle-2712] | - |
| USB host 0 / 1 | 0x200000 / 0x300000 | `snps,dwc3` |

(all others from [rp1-dtsi])

**USB.** Two DesignWare xHCI 1.2 controllers, each with one USB2 and one USB3 PHY [rp1-ds]. They are plain MMIO, not separate PCI functions.

**Built-in keyboard.** An RP2040 running QMK, connected to RP1 over USB 1.1 (full speed); it uses one of RP1's USB 2.0 ports [heise] (Pi 500 teardown). On the 500+ the RP2040 sits on the keyboard PCB [cnx500plus].
- USB ID **2e8a:0011** (500+); the Pi 500 is 2e8a:0010 [kbd-script].
- BCM2712 `gio` GPIO 21 is KEYB_RUN, 18 is KEYB_BOOTSEL [500-dts]. RUN low holds it in reset. Raspberry Pi's tool releases it by driving RUN high [kbd-script].
- Which xHCI controller/port it is on, and whether a hub sits between, is **UNCONFIRMED**. Enumerate both.

**Minimum for keyboard input:**
1. `pciex4_reset=0`; map 0x1f_0000_0000 + 4 MB as device memory.
2. Read the RP1 chip ID at 0x1f_0000_0000; expect 0x20001927 [fw1833].
3. Bring up xHCI (reset, DCBAA, command ring, event ring), polling. Full DWC3 core setup may be needed; the DTS lists several `snps,*` quirks [rp1-dtsi]. Whether firmware leaves DWC3 in host mode is **UNCONFIRMED**.
4. Enumerate, find an interface with HID boot protocol, SET_PROTOCOL(boot), poll the interrupt-IN endpoint. That the QMK firmware exposes a boot-protocol interface is likely but **UNCONFIRMED**.
5. Later, interrupts: RP1 MSI-X -> MIP0 at 0x10_0013_0000 -> GIC SPI 128-191, edge [dtsi]. RP1 sources: USB0 = 31, USB1 = 36 [rp1-h]. With vector n on SPI 128+n that gives SPI 159 / 164 (derived).

**DMA addresses.** The DTS maps RP1 addresses 0x00_... to PCIe 0x10_..., which RC2 maps to RAM at 0 [5b-dts] [dtsi]. So RP1 masters can use plain physical addresses (derived), provided the firmware's inbound windows match the DTS (**UNCONFIRMED**). USB DMA coherency is also **UNCONFIRMED**; assume non-coherent and do cache maintenance.

## 5. Storage

- **SD:** `brcm,bcm2712-sdhci`, host 0x10_00ff_f000 (0x260), cfg 0x10_00ff_f400, SPI 273, 200 MHz clock [dtsi]. Standard SDHCI, on the SoC and not behind RP1. Card detect, power and 1.8 V select are AON GPIOs 5, 4 and 3 [500-dts].
- **NVMe:** external PCIe, RC1 (`pcie1` = `pciex1`) [pi-dtsi], x1, Gen 2 by default [cnx500plus]. M.2 power enable is `gio` GPIO 15 (M2_PWR_EN), detect is 14 [500-dts]. Outbound window: CPU 0x1b_8000_0000 -> PCIe 0x8000_0000 [ds-dtsi].
- Pi 5 logs show the bootloader turning NVMe off when it moves to the next boot mode [ee687]. After a netboot, expect to need a full RC1 driver (derived).
- The node is disabled by default; the firmware sets `dtparam=nvme` only when booted from NVMe [notes]. Add it by hand for netboot if the kernel relies on `status`.
- **The NVMe ships with Raspberry Pi OS. Keep it intact:** it is the easiest way to edit the EEPROM config.

## 6. Display

- Pi 5 logs show the firmware allocating a framebuffer before the kernel starts: `FB0 disp 0 max-fb 1 1920x1080 stride 3840 base 0x3f800000`, i.e. **16 bpp** by default [ee687].
- Raspberry Pi engineers describe it as the bootloader's diagnostic screen: fixed format, 640x480/720p/1080p, not settable by the OS. `framebuffer_depth` and `framebuffer_swap` in config.txt are said to still work. Firmware-side display is not officially supported on Pi 5. [fw1904]
- The mailbox property interface is present at 0x10_7c01_3880 (`brcm,bcm2835-mbox`, SPI 33) [dtsi], but Pi 5 supports only a small subset of tags [circle-doc]. Circle and U-Boot get their framebuffer this way [circle-fb] [uboot-fb]. In one report set-depth was ignored **and the reported depth was wrong** [fw1904]: derive bpp from pitch / width.
- D0 silicon (this board) treated alpha 0 as transparent, giving a black screen. Fixed in the June 2025 EEPROM release [fw1971] [notes]. Write alpha 0xff anyway and keep the EEPROM current.
- `simple-framebuffer` DT node: absent from the DTS sources; Raspberry Pi mentions "the simple framebuffer" in release notes [notes]. Whether the firmware adds the node on this board is **UNCONFIRMED**. Dump the live DTB to find out.
- Connect HDMI before power-on; with no display detected the log has no FB0 line [bsd-log]. Which of the two ports is preferred is **UNCONFIRMED**.
- Native mode setting means driving HVS, pixel valve and HDMI directly. Out of proportion for this project; use the firmware framebuffer.

## 7. Network boot

**Does the bootloader netboot although Ethernet is behind RP1?** **Yes on BCM2712.** A Pi 5 log shows link-up, DHCP and TFTP [ee687], and the docs place Pi 5 netboot in the EEPROM [net-doc]. The 500+ uses the same bootloader, but no explicit 500/500+ netboot report was found: **UNCONFIRMED on this exact board**, expected to work.

**Boot order.** Nibbles are read right to left: 1 SD, 2 network, 4 USB, 6 NVMe, 7 HTTP, f restart [eeprom-doc]. Use `BOOT_ORDER=0xf621`: SD (rescue), network, NVMe, repeat. With the Mac not serving, the machine still boots Raspberry Pi OS.

**Set it once,** from Raspberry Pi OS on the NVMe, with `sudo rpi-eeprom-config --edit` [eeprom-doc]:
```
[all]
BOOT_UART=1
BOOT_ORDER=0xf621
```
To recover from a bad EEPROM config, write the "Bootloader" utility image to an SD card with Raspberry Pi Imager [boot-eeprom]. To test netboot once without changing the config: `sudo vcmailbox 0x0003808b 4 4 0xf4612; sudo reboot` [boot-doc].

**What it requests.**
- DHCP: the TFTP server comes from option 66, or, if option 43 contains "Raspberry Pi Boot", from the server identifier (option 54). `TFTP_IP` in the EEPROM config overrides both. [nobodd] [eeprom-doc]
- TFTP, in order in a Pi 5 log: `<serial>/config.txt`, `<serial>/pieeprom.sig` (a miss is fine), `<serial>/<dtb>`, `config.txt` again, `<serial>/<kernel>`, DTB again, `overlays/overlay_map.dtb` [ee687].
- `<serial>` is the last 8 hex digits. `TFTP_PREFIX=1` with `TFTP_PREFIX_STR` sets a fixed directory, `2` uses the MAC. If the prefixed directory has no boot files the prefix is dropped and the TFTP root is used. [eeprom-doc] [nobodd]

**HTTP boot** exists (mode 7), but fetches only `boot.img` + `boot.sig`, and the image **must be signed**, with your public key added to the EEPROM [http-doc]. That is a FAT image to build and sign for each kernel. Use TFTP.

### macOS host

`brew install dnsmasq` (2.93 current [brew]). The configs below are adapted from [net-tut] and [gilbraltar] and were not run on macOS. Substitute the interface (`networksetup -listallhardwareports`) and addresses.

*Option A, direct cable or isolated switch (recommended).* Give the Mac's Ethernet port 192.168.42.1/24 by hand.
```
# r9-netboot.conf
port=0
interface=en7
bind-interfaces
dhcp-range=192.168.42.16,192.168.42.64,12h
log-dhcp
enable-tftp
tftp-root=/Users/you/r9-tftp
pxe-service=0,"Raspberry Pi Boot"
```
*Option B, existing LAN with its own DHCP server.* Replace the `dhcp-range` line with proxy mode: `dhcp-range=192.168.1.255,proxy` (your LAN's broadcast address).

Run it in the foreground: `sudo $(brew --prefix)/sbin/dnsmasq -d -C r9-netboot.conf`

*Option C, no DHCP at all.* Set `TFTP_IP`, `CLIENT_IP` and `SUBNET` in the EEPROM config; DHCP is then skipped and only a TFTP server is needed [eeprom-doc].

TFTP root (flat; relies on the prefix fallback):
```
r9-tftp/config.txt
r9-tftp/bcm2712-rpi-500.dtb
r9-tftp/r9.img
```

**Pitfalls**
- Wired port only, no Wi-Fi [net-doc].
- After `config.txt` and the DTB check, a failed download cannot fall back to the next boot mode [ee687]. `BOOT_WATCHDOG_TIMEOUT` in the EEPROM config recovers from this [eeprom-doc].
- Old EEPROMs could not TFTP very large files; fixed 2025-09-23 [notes].
- `POWER_OFF_ON_HALT` defaults to 1 on keyboard models, so a halted board needs the power button [eeprom-doc].
- macOS-specific, from general knowledge, **UNCONFIRMED**: the firewall may block dnsmasq; Internet Sharing runs its own DHCP server on port 67; the interface must have link before dnsmasq binds.

## 8. What a Pi 4 kernel must change

"r9" notes come from reading the current tree.

1. Peripheral base is 0x10_7c00_0000, not 0xfe00_0000. r9: `pre_mmu/util.rs` hard-codes `MMIO_BASE = 0xfe000000`.
2. No mini UART [uart-doc]; the console is PL011 UART10. r9: `uartpl011.rs` requires a `brcm,bcm2835-gpio` node, sets pulls on GPIO 14/15 and changes the UART clock by mailbox. All three are wrong here.
3. No BCM2835-style GPIO block: header pins are on RP1, on-board signals on `brcm,brcmstb-gpio` [dtsi].
4. Core number is in MPIDR Aff1. r9: `l.S` tests `mpidr & 0xff`, which is 0 on **every** A76 core. Harmless while PSCI holds the secondaries, wrong once SMP starts.
5. Secondaries start by PSCI over SMC, not a spin-table.
6. The GIC is at a new address; same GIC-400 programming model. Take interrupt numbers from the DTB (UART10 differs between C1 and D0).
7. USB, Ethernet and header GPIO/UART are all behind RP1 over PCIe. The Pi 4's VL805 USB controller is gone.
8. SD is `brcm,bcm2712-sdhci`, not the BCM2711 `emmc2`.
9. Most mailbox tags are gone; don't use it for UART clocks.
10. Low 512 KiB belongs to TF-A.
11. 16 GB of RAM: physical page tracking must not assume 4 or 8 GB.
12. Cortex-A76 (Armv8.2) rather than A72. Speculation is more aggressive, so missing barriers or TLB/cache maintenance that happened to work on A72 or QEMU may fail (general knowledge).
13. QEMU master builds only the BCM2835-2838 Pi machines, none for BCM2712 [qemu]. Develop on `raspi4b`/`virt`, discover everything from the DTB, and test on hardware often.

## 9. Bring-up order

Each stage needs the previous one. Lines quoted from Pi 5 logs may differ slightly on a 500+.

| # | Goal | Expect on the UART |
|---|---|---|
| 0 | Probe wired, stock OS, `BOOT_UART=1` | `RPi: BOOTSYS release ...`, `RP1_BOOT chip ID: 0x20001927`, `Boot mode: ...` |
| 1 | Netboot reaches the Mac | `Boot mode: NETWORK (02)`, `Link ready`, `TFTP_GET: ... config.txt`; matching dnsmasq log |
| 2 | Kernel image accepted | `Loading 'r9.img' to ... offset 0x80000`, then `MESS:...: Starting OS` |
| 3 | First instruction: a few lines of asm write `R` to 0x10_7d00_1000, then spin | `R` after `Starting OS`. No MMU, no DTB, no UART init |
| 4 | Print CurrentEL, MPIDR, MIDR, CNTFRQ, x0, DTB magic | EL2, 54 MHz expected, magic `d00dfeed` |
| 5 | Drop to EL1, MMU on, UART mapped high | Banner printed after the MMU switch |
| 6 | Parse the DTB: model, memory, reserved regions | `Raspberry Pi 500`, about 16 GB. Dump the live DTB once and keep it |
| 7 | Exception vectors | Deliberate `brk` prints a register dump |
| 8 | GIC and timer (INTID 30) | Tick count rising once a second |
| 9 | UART10 receive interrupt (from the DTB; SPI 120) | Typed characters echo |
| 10 | PSCI SYSTEM_RESET as a `reboot` command | Bootloader log restarts; edit-build-boot loop now needs no hands |
| 11 | Userspace shell as on QEMU | Same prompt as QEMU |
| 12 | Framebuffer | UART prints base, pitch, size; screen fills with a test pattern |
| 13 | RP1 access (`pciex4_reset=0`) | Chip ID `20001927` read by the kernel |
| 14 | xHCI, polled; enumerate both controllers | Device list including `2e8a:0011` |
| 15 | Keyboard input, then MSI-X instead of polling | Key presses from the built-in keyboard |
| 16 | SD card, read-only | CID and partition table |
| 17 | SMP by PSCI `CPU_ON` | Four cores report in |
| 18 | NVMe (RC1 driver) | Identify string. Read-only until trusted |

If stage 3 prints nothing but `Starting OS` appears: check the load address against the link address, then that nothing reprogrammed the UART. If `Starting OS` never appears, the fault is in config.txt, the DTB or TFTP, not the kernel.

## Sources

Repo shorthand: LX = https://github.com/raspberrypi/linux/blob/rpi-6.12.y, DOC = https://github.com/raspberrypi/documentation/blob/master/documentation/asciidoc/computers, TFA = https://github.com/ARM-software/arm-trusted-firmware/blob/master, RTFA = https://github.com/raspberrypi/arm-trusted-firmware/blob/bcm2712

- [dtsi] LX/arch/arm64/boot/dts/broadcom/bcm2712.dtsi
- [ds-dtsi] same directory, bcm2712-ds.dtsi; [pi-dtsi] bcm2712-rpi.dtsi; [5b-dts] bcm2712-rpi-5-b.dts; [d0-dts] bcm2712d0-rpi-5-b.dts; [500-dts] bcm2712-rpi-500.dts; [rp1-dtsi] rp1.dtsi
- [dts-dir] https://github.com/raspberrypi/linux/tree/rpi-6.12.y/arch/arm64/boot/dts/broadcom
- [rp1-h] LX/include/dt-bindings/mfd/rp1.h; [rp1-mfd] LX/drivers/mfd/rp1.c; [booting] LX/Documentation/arch/arm64/booting.rst
- [fw-boot] https://github.com/raspberrypi/firmware/tree/master/boot
- [boot-doc] DOC/config_txt/boot.adoc; [uart-doc] DOC/configuration/interfaces.adoc; [kbd-doc] DOC/keyboard-computers/intro.adoc
- [bootflow] DOC/raspberry-pi/bootflow-eeprom.adoc; [eeprom-doc] DOC/raspberry-pi/eeprom-bootloader.adoc; [boot-eeprom] DOC/raspberry-pi/boot-eeprom.adoc
- [net-doc] DOC/raspberry-pi/boot-net.adoc; [http-doc] DOC/raspberry-pi/boot-http.adoc; [net-tut] DOC/remote-access/network-boot-raspberry-pi.adoc
- [m2-photo] DOC/keyboard-computers/images/M2-step-5.jpg
- [notes] https://github.com/raspberrypi/rpi-eeprom/blob/master/firmware-2712/release-notes.md
- [ee672] https://github.com/raspberrypi/rpi-eeprom/issues/672; [ee687] https://github.com/raspberrypi/rpi-eeprom/issues/687
- [fw1833] https://github.com/raspberrypi/firmware/issues/1833; [fw1904] https://github.com/raspberrypi/firmware/issues/1904; [fw1971] https://github.com/raspberrypi/firmware/issues/1971; [fw2044] https://github.com/raspberrypi/firmware/issues/2044
- [rp1-ds] https://pip.raspberrypi.com/documents/RP-008370-DS-rp1-peripherals.pdf; [dbg-spec] https://datasheets.raspberrypi.com/debug/debug-connector-specification.pdf
- [tfa-doc] TFA/docs/plat/rpi5.rst; [tfa-hw] TFA/plat/rpi/rpi5/include/rpi_hw.h; [tfa-plat] TFA/plat/rpi/rpi5/include/platform_def.h; [tfa-common] TFA/plat/rpi/common/rpi3_common.c
- [tfa-rpi5], [rpi-tfa] RTFA/plat/rpi/rpi5/rpi5_bl31_setup.c; [rpi-tfa-hw] RTFA/plat/rpi/rpi5/include/rpi_hw.h; [rpi-tfa-mk] RTFA/plat/rpi/rpi5/platform.mk; [rpi-tfa-pm] RTFA/plat/rpi/common/rpi3_pm.c
- [circle-cfg] https://github.com/rsta2/circle/blob/master/boot/config64.txt; [circle-fb] https://github.com/rsta2/circle/blob/master/lib/bcmframebuffer.cpp; [circle-2712] https://github.com/rsta2/circle/blob/master/include/circle/bcm2712.h (GPL: facts only, don't copy)
- [circle-doc] https://circle-rpi.readthedocs.io/en/50.1/basic-system-services/firmware-access.html
- [uboot-fb] https://github.com/u-boot/u-boot/blob/master/drivers/video/bcm2835.c (GPL)
- [kbd-readme] https://github.com/raspberrypi/keyboard-firmware/blob/main/README.md; [kbd-script] https://github.com/raspberrypi/keyboard-firmware/blob/main/rpi-keyboard-fw-update
- [heise] https://heise.de/-10196209; [core] https://core-electronics.com.au/guides/raspberry-pi-500-plus-teardown-and-overview/
- [cnx500plus] https://www.cnx-software.com/2025/11/08/raspberry-pi-500-mechanical-keyboard-pc-review-with-raspberry-pi-os-trixie/; [cnx500-photo] https://www.cnx-software.com/wp-content/uploads/2024/12/Raspberry-Pi-500-board.webp
- [nobodd] https://nobodd.readthedocs.io/en/latest/explain-pi-netboot.html; [gilbraltar] https://git.robur.coop/dinosaure/smol-gilbraltar/src/branch/main/doc/dev.md
- [bsd-log] https://lists.freebsd.org/archives/freebsd-arm/2025-February/004530.html; [brew] https://formulae.brew.sh/formula/dnsmasq
- [qemu] https://github.com/qemu/qemu/blob/master/hw/arm/meson.build
