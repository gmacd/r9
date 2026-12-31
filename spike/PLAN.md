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

Plan 9 binary compatibility. Networking was out of scope until Graham brought it in on
2026-12-30, as M22, after M17 to M21. Porting code from `upstream/main` or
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
| M9 | Graphics and input | Framebuffer, keyboard and mouse, compositor, rio-like windows (`milestones/M9.md`, `M9-windows.md`, `M9-desktop.md`) |
| M10 | Editor | acme-like editor (`milestones/M10.md`) |
| M11 | PCIe and RP1 | A PCIe root complex driver for BCM2712; RP1's clocks, pins, resets and interrupts; the header UART driven wholly by r9 |
| M12 | Pi 500+ | Everything above on real hardware (`milestones/M12.md`) |
| M13 | USB | xHCI, a keyboard and a mouse, on `virt` and the Pi 500+; before the rest of M9 (`milestones/M13.md`) |
| M14 | Doom | The C game, ported, as a user program on the Pi 500+, with sound over HDMI (`milestones/M14.md`) |
| M15 | SD card image | An image that starts the Pi 500+ from its card alone: a core in the RAM drive, the rest on the card, which programs can write to |
| M16 | Bluetooth | A Bluetooth mouse on the Pi 500+ (`milestones/M16.md`) |
| M17 | Debugging | A program that crashed or hangs can be looked into on r9 itself: stack with names, memory, registers, breakpoints (`milestones/M17.md`) |
| M18 | Processes that share memory | `rfork` with shared memory, `rendezvous`, semaphores, and a library of threads and channels (`milestones/M18.md`) |
| M19 | Everyday tools | The commands that are missed daily, and history in the shell (`milestones/M19.md`) |
| M20 | Users and permissions | Owners of processes, files and posted names, and a login (`milestones/M20.md`) |
| M21 | Plumber | Text that is clicked in any window goes to the program for it (`milestones/M21.md`) |
| M22 | Networking | `/net` with IP, UDP, TCP and DNS, on QEMU and then on the Pi 500+ (`milestones/M22.md`) |
| M23 | All of 9P | every message and rule of 9P2000, in the client and the servers, with nothing added (`milestones/M23.md`) |
| M24 | Drivers as programs | a program may have a device's registers and interrupts, the SD card first; low priority (`milestones/M24.md`) |
| M25 | The page allocator | measure the bitmap, compare it with other designs, and recommend one to Graham (`milestones/M25.md`) |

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
  programs (S-4, done). Unchanged otherwise.
- R9O-49 is established and left open (decision 16).
- No change to the order of M7 to M12.

### After M5 (2026-12-28)

- M5 closed with twenty subtasks where eight were planned. The kernel
  has Chans and devices, pipes, per-process name spaces with bind, mount
  and unions, a 9P2000 client, and `exec` from any file. `ramfs`, a file
  server in user space, serves `/tmp`; `init` runs commands from it. Its
  first real 9P peer found no bug in the mount device, the codec or
  `exec`.
- What the reviews taught, now in `PROCESS.md` or the gate: a published
  format is checked against its document, not memory; a suite with new
  tests is run a hundred times before it merges; the dist step refuses
  a kernel stack frame over 2 KiB; user space starts at 64 KiB
  (decision 21).
- M6 planned in `milestones/M6.md` with eleven subtasks: interruptible
  sleeps and notes first, then the console as a terminal, then `rc` and
  the commands, ending with a boot to the shell.
- M7 (storage) gains nothing new; its file server can start from
  `memfs`'s shape. S-7, S-20 and S-21 (copying at fork, large address
  spaces, shared text) want one piece of work, copy on write and text
  segments: placed before M8, where the locking is audited anyway.
- M9's screen and M11 (PCIe and RP1) ran beside M5 in other sessions and
  are merged. M12 needs the instruction-cache work of M5-T7d checked on
  the board.
- No change to the order.

### After M6 (2026-12-28)

- M6 closed with eleven subtasks, some in several parts. r9 boots to an
  `rc` prompt on the console: notes and the interrupt key, a terminal
  line discipline in the kernel, `rc`, and every core command (`ls`,
  `cat`, `echo`, `cp`, `mv`, `rm`, `mkdir`, `grep`, `sed`, `wc`, `ps`,
  `kill`, `bind`, `mount`, `date`, `ed`). The checks `init` made are the
  `selftest` program, which the boot check types at the prompt. The
  build before the shell passed on the Pi 500+ over the header UART.
- What the reviews taught: an independent reviewer who writes cases
  from the reference sheet before reading the author's tests finds what
  the author's tests cannot (`sed`, `ed`, `rc`); the local model's
  `sed` passed its own gate and was mostly rewritten, so it no longer
  implements at that size; two branches can each be right and their
  merge wrong (the `rfork n` check), so the gate runs on the merged
  tree; moving a check can weaken it without deleting it (T10).
- M7 planned in `milestones/M7.md`: first the programs a user misses in
  the first minute, then virtio-blk, a disk file system of r9's own
  (decision 22) with a host tool, its server, and SD on the Pi 4.
- Copy on write and shared text (S-7, S-20, S-21) stay before M8. The
  other session's segments are merged, and are shared memory (`#g`,
  `segattach`) only: `rfork` still copies every page a process owns, and
  `exec` still reads a copy of the text for each. Checked on 2026-12-28.
  Nothing is left to wait for, so M8 starts with this work.
- M8 gains notes from M6: what holds only on one CPU in the fork copy,
  the console's single caller, and the one-CPU halt path of `init`.
- M12 gains: a paste on a real UART, an interactive session on the
  board, and the shell's typed boot check through `netboot --expect`.
- No change to the order.

### M9's screen (2026-12-27)

- Started early, beside M5, on `spike/m9-screen`: `milestones/M9.md`. Drawing
  without tearing, shared memory and a screen on `virt` are its steps T5 to T7.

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
  it. M11 removed H4's temporary parts: the hard-coded RP1 address in the
  served device tree with T4, polling for console input with T5, except as a
  fallback, and the `config.txt` settings `enable_rp1_uart=1` and
  `pciex4_reset=0` with T6.

### Closer to Plan 9 (2026-12-30)

- Graham chose M17 to M21 from a list of ten gaps, and M22 once those are done. Debugging comes first,
  so that the later ones are developed with it.
- Not chosen now: `import`, `exportfs` and `cpu`; a draw device and fonts; snapshots of the file system;
  building programs on r9.
- Large milestones start with a review of what Plan 9, 9front, Linux, QNX and recent work do, as sheets in
  `reference/`. The sheets are made from manuals, papers and specifications, not from sources: the clean room holds.
- M19 needs nothing of the others, so its commands can be made beside them.
