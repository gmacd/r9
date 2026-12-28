# Status

Updated: 2026-12-28

- Milestone: M7 (storage), planned in `milestones/M7.md`.
- Subtask: M7-T1 (the programs a user misses first) is next.
- Done: M0, M1, M2, M3, M4, M5, M6.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H1 (netboot, `hardware/H1.md`) and H4 (console on the header UART, `hardware/H4.md`) passed on the Pi 500+ on 2026-12-27. The kernel with M5-T3a printed every line of `boot-expect/raspi4b.txt` there, exec and typed input included. The debug connector inside the case is untested. M11 (`milestones/M11.md`) runs beside M5 on `spike/m11-pcie`: r9 brings up the PCIe link and the header UART itself, with the stock device tree and no firmware settings.
- On the board: the build before the shell (notes, the terminal console, the commands) passed `netboot --expect spike/boot-expect/virt.txt` on the Pi 500+ on 2026-12-28. The shell's boot check has not run there.
- Waiting on Graham: nothing.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
