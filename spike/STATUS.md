# Status

Updated: 2026-12-27

- Milestone: M5 (files and namespaces).
- Subtask: M5-T6a, open Chans, create and remove, the env device, with the implementer.
- Done: M0, M1, M2, M3, M4.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H1 (netboot, `hardware/H1.md`) and H4 (console on the header UART, `hardware/H4.md`) passed on the Pi 500+ on 2026-12-27. The kernel with M5-T3a printed every line of `boot-expect/raspi4b.txt` there, exec and typed input included. The debug connector inside the case is untested. The served device tree holds a temporary RP1 address, which M11 removes.
- Waiting on Graham: nothing.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
