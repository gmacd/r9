# Status

Updated: 2026-12-28

- M7 (storage, `milestones/M7.md`) is done: all of T1 to T8 is merged.
- M8 (SMP, `milestones/M8.md`) is done, on the Pi 500+ too, and merged.
- M13 (USB, `milestones/M13.md`) and M14 (Doom, `milestones/M14.md`) work on the Pi 500+ on four CPUs, and are merged.
- M15 (an SD card image, `milestones/M15.md`): `xtask image` makes a card that starts the Pi 500+ without a network, also with Doom. The card is only read there; writing to it is next (T3), on the card Graham gave for it.
- M9 (the desktop) goes on in the session that did M8, on `spike/m9-desktop`; its shared memory, windows, screen and scheduler are merged here.
- Done: M0, M1, M2, M3, M4, M5, M6, M7.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H1 (netboot, `hardware/H1.md`) and H4 (console on the header UART, `hardware/H4.md`) passed on the Pi 500+ on 2026-12-27. The kernel with M5-T3a printed every line of `boot-expect/raspi4b.txt` there, exec and typed input included. The debug connector inside the case is untested. M11 (`milestones/M11.md`) runs beside M5 on `spike/m11-pcie`: r9 brings up the PCIe link and the header UART itself, with the stock device tree and no firmware settings.
- Netboot confirmed working on the Pi 500+ on 2026-12-28, served from the Linux build machine.
- On the board: `r9-spike1` at 76b62c9, with M7-T4, passed `netboot --header-uart --expect spike/boot-expect/raspi4b.txt` on the Pi 500+ on 2026-12-28, served from the Linux build machine.
- Waiting on Graham: nothing.

## Left by M7

- The board: M7-T4 is done with the Pi 500+; M13-T1 is next.
- The SD card was only tried under QEMU (S-50), and is slow (S-33). The Pi 500+ has another
  controller, with which it works (M12-T1; written since M15-T3).
- `diskfs` is at version 2 of its format: an image made before T7 has to be made again.
- All command checks: 6.3 s in memory, 31.3 s on a virtio disk, 26.1 s with
  flushes free on the host (one run each). Flushing is not the main cost, so
  it stays; a block cache is left to S-29.
- T4 adds 3.3 s to a boot on `raspi4b`.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
