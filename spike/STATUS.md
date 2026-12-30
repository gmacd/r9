# Status

Updated: 2026-12-30

## Where things are

| Milestone | State |
|---|---|
| M0 to M8, M11 | done |
| M9, the desktop | all code is merged, T12 to T19. Left: T17 and T20 on the Pi, and what `milestones/M9-desktop.md` lists under "To try on the Pi" |
| M10, `acme` | done and merged, T8 and T10b too. Those two haven't been on the Pi |
| M12, the Pi 500+ | T1 is done. What else belongs in it is not written down yet |
| M13, USB | done; no real external hub was tried |
| M14, Doom | done |
| M15, the SD card image | all code is merged, T4 (loss of power) too. Writing to the card was only tried in QEMU; T5, its speed, needs the board |
| M16, Bluetooth | an outline. It needs the board from its first step |
| M17, debugging | in work. Merged: T1 to T7, T11 and T12. T8 and T9, writes and the debugger `db`, are reviewed on `spike/m17-t9-step` and wait for their stress. T10, `ratrace`, is in review. T13, file and line in stacks for calls only, was agreed by Graham on 2026-12-30 |
| M18, shared memory | planned and decided; after M17 |
| M19, everyday tools | in work. Merged: T1 to T4, T6 and T7, so `awk`, `man` and the shell's history, and long argument lists (S-101) and a faster heap for programs (S-81). `tar`, `dircp` and `time` with user and system times too. `bc`, `fmt`, `file` and `ns` are reviewed and come next |
| M20, users; M21, the plumber | outlines; after M18 |
| M22, networking | a review and Graham's decisions; after M17 to M21 |

## Waiting for Graham

- The board: the desktop, `acme`, writing to the card, sound after a restart from Raspberry Pi OS (S-65), and the
  Ethernet after a network boot (S-69). One list for one sitting is `checkpoints/next-board-session.md`, ready to be used.
- M20, users: the eight decisions of `reference/users.md` section 9 (branch `spike/m20-users`). The user is called `r9`; the rest is open.
- M21, the plumber: the decisions of `reference/plumber.md` section 9 (branch `spike/m21-plumber`).
- A choice: whether a window goes when its program has ended and one with `&` goes on (S-67).
- A choice, once it is timed on the board: records of calls in all functions, or only in those that call others (decision 67).

## On the board so far

- `r9-spike1` at 3a28a25 passed `spike/board-expect/pi500.txt` on 2026-12-29 by remote reset, the slot empty (`hardware/rp1-usb.md`).
- The desktop with its menus and `acme` were used by Graham the same evening, at 136c723 (`milestones/M9-desktop.md`, `milestones/M10.md`).
- The board starts from the SD card alone, and Doom plays from it.
- The debug connector inside the case is untested; the console is on the header UART.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the milestone. `git log r9-spike1` shows what is merged, and the branches
`spike/m*-t*` that aren't are in work. Several sessions share the build machine: the gate and stress runs go one at a time, under
`flock "$(git rev-parse --path-format=absolute --git-common-dir)/r9-gate.lock"`. Nothing is pushed without Graham's leave.
