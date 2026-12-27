# Status

Updated: 2026-12-27

- Milestone: M5 (files and namespaces). Hardware step H1 is ready for Graham: `hardware/H1.md`.
- Subtask: M5-T3b, system calls with interrupts enabled, with the implementer.
- Done: M0, M1, M2, M3, M4.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H4 (console on the header UART, `hardware/H4.md`) is merged and has not run on the board.
- Waiting on Graham: run `hardware/H1.md` at the Pi 500+ when convenient. Not blocking.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
