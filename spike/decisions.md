# Decisions

Decisions the planner took without asking. Newest last.

| # | Date | Decision | Why |
|---|---|---|---|
| 1 | 2026-12-25 | QEMU `virt` runs with `gic-version=2`. | Every Pi target has a GICv2, so one driver covers all three machines. |
| 2 | 2026-12-25 | One kernel image picks its machine from the device tree. | Avoids per-board builds and `cfg`s. |
| 3 | 2026-12-25 | User executables are static ELF64. | It is what the Rust toolchain emits; a loader for it is small. |
| 4 | 2026-12-25 | The file protocol is plain 9P2000. | Smallest dialect that does the job; no Unix extensions needed. |
| 5 | 2026-12-25 | Block, framebuffer and input drivers are kernel devices; file systems and the window system are user-space 9P servers. | Plan 9's split, with QNX's user-space graphics as Graham chose. |
| 6 | 2026-12-25 | Pi 500+ work runs as a hardware track beside the milestones. | It needs Graham at the board, so it must not block the QEMU work. |
| 7 | 2026-12-25 | Netboot uses the Pi bootloader's own TFTP client; the host side is an `xtask` command. | The kernel needs no network stack, which is out of scope. |
| 8 | 2026-12-25 | R9O-19 is closed without its BRK self-test. | The scripted boot check now covers a returning exception through the GIC self-test. |
