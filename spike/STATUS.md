# Status

Updated: 2026-12-27

- Milestone: M5 (files and namespaces).
- Subtask: M5-T7d (exec in pieces) and T8a (the libr9 heap), with the implementer.
- Done: M0, M1, M2, M3, M4.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H1 (netboot, `hardware/H1.md`) and H4 (console on the header UART, `hardware/H4.md`) passed on the Pi 500+ on 2026-12-27. The kernel with M5-T3a printed every line of `boot-expect/raspi4b.txt` there, exec and typed input included. The debug connector inside the case is untested. M11 (`milestones/M11.md`) runs beside M5 on `spike/m11-pcie`: r9 brings up the PCIe link and the header UART itself, with the stock device tree and no firmware settings.
- Waiting on Graham: nothing.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
