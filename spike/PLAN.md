# Plan

## Goal

A small, understandable kernel with good interfaces, and enough user space to
run the core Plan 9 commands, then a rio-like window system and an acme-like
editor. Plan 9 is the strongest influence, QNX the second.

## Targets

- QEMU `virt` (primary development target, virtio devices, GICv2).
- QEMU `raspi4b`.
- Raspberry Pi 500+ (BCM2712) on real hardware, netbooted, with a debug UART.

x86_64 and riscv64 stay in the tree and keep building. They get stubs when a
portable interface needs them, and nothing else.

## Out of scope

Networking. Plan 9 binary compatibility. Porting code from `upstream/main` or
the `origin/aarch64-*` branches (the spike is clean-room from this fork).

## Architecture

- **Kernel**: memory, processes, scheduling, traps, a small set of kernel
  devices, per-process namespaces and a 9P client. Portable code lives in
  `port`, machine code in `aarch64`.
- **Everything is a file**: kernel devices implement one `Dev` trait; user
  servers speak 9P2000 over pipes; `bind` and `mount` build each process's
  namespace.
- **Kernel devices**: root, cons, env, proc, pipe, dup, mnt, sd (block),
  fb (framebuffer), input, segment (named shared memory).
- **User space**: Rust `no_std` programs in `user/`, linked against one
  runtime library. Static ELF64 executables.
- **File systems run in user space** as 9P servers: a ramfs loaded from the
  boot image, then a disk file system.
- **Graphics follow QNX**: the kernel only exposes the raw framebuffer and
  input events. A user-space compositor owns the screen, shares window
  buffers through memory segments, and serves each window's files over 9P.

## Milestones

| | Milestone | Result |
|---|---|---|
| M0 | Spike setup | Tracking files, gate script, scripted boot check |
| M1 | Interrupts and time | GICv2, timer tick, sound exception entry, UART input |
| M2 | QEMU virt | One kernel boots on `virt` and `raspi4b`, chosen from the device tree |
| M3 | Kernel core | Memory cleanup, per-CPU state, interrupt-safe locks, processes, scheduler, sleep and wakeup |
| M4 | User mode | Address spaces, EL0, system calls, ELF loader, first user program |
| M5 | Files and namespaces | Chan and Dev, core devices, pipes, bind and mount, 9P client, boot ramfs |
| M6 | User land | Runtime library, `rc`, the core commands, boot to a shell |
| M7 | Storage | virtio-blk and SD drivers, a disk file system server |
| M8 | SMP | All cores scheduled, locking audited |
| M9 | Graphics and input | Framebuffer, keyboard and mouse, compositor, rio-like windows |
| M10 | Editor | acme-like editor |
| M11 | PCIe and RP1 | A PCIe root complex driver for BCM2712; RP1's clocks, pins, resets and interrupts; the header UART driven wholly by r9 |
| M12 | Pi 500+ | Everything above on real hardware |

Core commands: rc, ls, cat, echo, cp, mv, rm, mkdir, grep, sed, wc, ps, kill,
bind, mount, date, ed.

The Pi 500+ work is also a **hardware track** that runs beside the milestones,
because it needs Graham at the board: H1 (netboot and a serial banner) is
prepared straight after M2, and later steps follow the milestone that
provides their software. M12 closes what remains.

Each milestone is planned in detail when it starts, in
`milestones/M<n>.md`. After each one, the remaining milestones are reviewed
and this file is updated.

## Milestone reviews

- After M1 (2026-12-25): no change to the order. M2 gains load-address
  independence, found while planning it: `virt` loads the kernel at
  0x4008_0000 and the Pi 500+ has its devices elsewhere again. M3 gains
  interrupt-safe locks.
- After M2 (2026-12-25): no change to the order. M3 is planned with eight
  subtasks. H1, the first hardware step, starts now beside M3.

### After M3 (2026-12-26)

- M4 planned in `milestones/M4.md`. `exec` moves to M5, where files exist;
  M4 starts programs from images built into the kernel.
- M5 is the largest remaining milestone and will be split when planned:
  Chan and Dev with the console and a ramfs first, then pipes, then bind
  and mount, then the 9P client.
- M8 (SMP) has carried notes in `milestones/M8.md` from M3.
- H1 is with Graham. The device tree checks on his board's tree passed on
  the host. H2 put the stock tree in the repository.
- Scheduling changes now need `spike/stress.sh`, not one gate run.

### After M4 (2026-12-27)

- M4 closed with eight subtasks. A program built from `user/` is loaded
  from ELF, runs at EL0, forks, waits, grows its heap and sleeps. `init`
  is the test: the boot check fails if any of its checks do, or if running
  it leaks a page.
- M5 planned in `milestones/M5.md` with eight subtasks. It takes `exec`
  and the boot file archive, and ends with a ramfs server in user space
  mounted over 9P, which was listed under M6 or later before.
- M6 gains notes (Plan 9's signals): the interrupt key and `kill` need
  them. M6 is then `rc`, the commands, and boot to a shell.
- M9 needs the segment device for shared window buffers and FP for user
  programs (S-4). Unchanged otherwise.
- R9O-49 is established and left open (decision 16).
- No change to the order of M7 to M12.

### Hardware track (2026-12-26)

- H3 merged: `cargo xtask netboot --serve` replaces dnsmasq. Graham proved
  the probe, the console in both directions and a TFTP fetch against
  Raspberry Pi OS, with the probe on the header UART.
- Graham keeps the case closed, so r9's console moves to the header UART,
  RP1's UART0. H4 (`hardware/H4.md`) does it with the firmware's set-up of
  RP1 and polled input.
- No milestone had PCIe. M11 (PCIe and RP1) is new, and the Pi 500+
  milestone becomes M12. USB, Ethernet and the built-in keyboard all sit
  behind RP1, and the NVMe drive behind another root complex, so M12 needs
  it. M11's last subtask removes H4's temporary parts: the `config.txt`
  settings `enable_rp1_uart=1` and `pciex4_reset=0`, the hard-coded RP1
  address 0x1c_0000_0000 that `cargo xtask netboot --header-uart` writes into
  the served device tree (`with_firmware_rp1_window` in `xtask/src/main.rs`),
  and polling for console input, which RP1's interrupts replace. Once r9 opens
  the PCIe window itself, the stock device tree's 0x1f_0000_0000 is right.
