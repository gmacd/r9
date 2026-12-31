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
| M15, the SD card image | all code is merged. Writing (T3), loss of power (T4) and speed (T5) were tried on the board on 2026-12-30; the speed is below what is wanted (S-91) |
| M16, Bluetooth | an outline. It needs the board from its first step |
| M17, debugging | done; what it came to is at the end of `milestones/M17.md` |
| M18, shared memory | in work. Merged: T1 to T4; T4 isn't done before the board has shown its flushes. T5 is in `spike/integrate12`, `db` with threads is reviewed for the round after |
| M19, everyday tools | in work. Merged: T1 to T4, T6 and T7, so `awk`, `man` and the shell's history, and long argument lists (S-101) and a faster heap for programs (S-81). `tar`, `dircp` and `time` with user and system times too. `bc`, `fmt`, `file` and `ns` are reviewed and come next |
| M20, users | in work. Merged: T1 to T7; nothing is refused yet in practice. T8 and T9 are for `spike/integrate14`. Graham reads `reference/what-users-may-not.md` before the round that turns the checks on (T9, T10) |
| M21, the plumber | begins now with T1 to T3 (`reference/plumber.md`) |
| M22, networking | a review and Graham's decisions; after M17 to M21 |
| M23, all of 9P | in work. The table is `reference/9p.md`; T2, the gaps that need no decision, is in `spike/integrate12` |
| M24, drivers as programs | planned on 2026-12-31 (`milestones/M24.md`), low priority, after M20 |
| M25, the page allocator | measured and compared in QEMU (`spike/m25-t2`); the board's figures come before Graham's choice |

## Waiting for Graham

- A sitting at the Pi with the card: a new image, the times of files (S-91), `halt` and `shutdown` from the card. The steps are in `checkpoints/card-session-integrate10.md`.
- 9P: six questions on what "full" means (`reference/9p.md` on `spike/m23-t1`). Windows: whether a command with `&` that only prints may lose its window from the screen (decision 151).
- How a new r9 gets onto the card: an update that keeps the files, recommended, or a new image each time (M20-T10).
- What a start does when `/adm` is broken: a shell with a clear message, recommended, or a question at the console (M20-T10).

## On the board so far

- `r9-spike1` at 3a28a25 passed `spike/board-expect/pi500.txt` on 2026-12-29 by remote reset, the slot empty (`hardware/rp1-usb.md`).
- The desktop with its menus and `acme` were used by Graham the same evening, at 136c723 (`milestones/M9-desktop.md`, `milestones/M10.md`).
- The board starts from the SD card alone, and Doom plays from it.
- 2026-12-30, at 375eaea: the whole of `checkpoints/next-board-session.md` but steps 1b and the card in the computer. The results are at the end of `hardware/H5.md`.
- 2026-12-30, by network boot with the self-tests: 153195e 11 of 11, b132131 (`halt`, `shutdown`, `reboot`, line numbers) 5 of 5, M18-T3 at 518372a 5 of 5; `reboot` 8 of 8 at 1089c2f. A step with the card in follows for S-91.
- The debug connector inside the case is untested; the console is on the header UART.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the milestone. `git log r9-spike1` shows what is merged, and the branches
`spike/m*-t*` that aren't are in work. Several sessions share the build machine: the gate and stress runs go one at a time, under
`flock "$(git rev-parse --path-format=absolute --git-common-dir)/r9-gate.lock"`. Nothing is pushed without Graham's leave.
