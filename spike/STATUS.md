# Status

Updated: 2026-12-28

- Milestone: M7 (storage), planned in `milestones/M7.md`. T1 to T5 and T8 are merged.
- Beside it, in sessions of their own: M8 on `spike/m8-smp`, M13 on `spike/usb`.
- M9 belongs to another session; its shared memory, windows, screen and scheduler are merged here.
- Done: M0, M1, M2, M3, M4, M5, M6.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H1 (netboot, `hardware/H1.md`) and H4 (console on the header UART, `hardware/H4.md`) passed on the Pi 500+ on 2026-12-27. The kernel with M5-T3a printed every line of `boot-expect/raspi4b.txt` there, exec and typed input included. The debug connector inside the case is untested. M11 (`milestones/M11.md`) runs beside M5 on `spike/m11-pcie`: r9 brings up the PCIe link and the header UART itself, with the stock device tree and no firmware settings.
- Netboot confirmed working on the Pi 500+ on 2026-12-28, served from the Linux build machine.
- On the board: `r9-spike1` at 76b62c9, with M7-T4, passed `netboot --header-uart --expect spike/boot-expect/raspi4b.txt` on the Pi 500+ on 2026-12-28, served from the Linux build machine.
- Waiting on Graham: the SD specifications for M7-T7.

## Next in M7

- The board: M7-T4 is done with the Pi 500+; M13-T1 is next.
- T6 (partitions) is on `spike/m7-t6-partitions`, in review.
- T7 (the SD card) needs the SD Association's simplified specifications, whose terms
  Graham has to accept.
- All command checks: 6.3 s in memory, 31.3 s on a virtio disk, 26.1 s with
  flushes free on the host (one run each). Flushing is not the main cost, so
  it stays; a block cache is left to S-29.
- T4 adds 3.3 s to a boot on `raspi4b`.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
