# Status

Updated: 2026-12-26

- Milestone: M4 (user mode). Hardware step H1 is ready for Graham: `hardware/H1.md`.
- Subtask: M4-T6, the ELF loader, with the implementer.
- Done: M0, M1, M2, M3.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H4 (console on the header UART) is planned in `hardware/H4.md`, not started; its step 0 passed at the board.
- Waiting on Graham: run `hardware/H1.md` at the Pi 500+ when convenient. Not blocking.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
