# Status

Updated: 2026-12-28

- Milestone: M7 (storage), planned in `milestones/M7.md`. T1, T2 and T3 are merged.
- In flight: M7-T4 on `spike/m7-t4-diskserver`, with a note in `checkpoints/` on its branch. `HANDOVER.md` says how to pick up.
- M9 belongs to another session; its shared memory, windows, screen and scheduler are merged here.
- Done: M0, M1, M2, M3, M4, M5, M6.
- Hardware: H3 (netboot served by xtask) is merged and checked against Raspberry Pi OS. H1 (netboot, `hardware/H1.md`) and H4 (console on the header UART, `hardware/H4.md`) passed on the Pi 500+ on 2026-12-27. The kernel with M5-T3a printed every line of `boot-expect/raspi4b.txt` there, exec and typed input included. The debug connector inside the case is untested. M11 (`milestones/M11.md`) runs beside M5 on `spike/m11-pcie`: r9 brings up the PCIe link and the header UART itself, with the stock device tree and no firmware settings.
- Netboot confirmed working on the Pi 500+ on 2026-12-28, served from the Linux build machine.
- On the board: `r9-spike1` at 92e6998, windows and the shell's typed boot check included, passed `netboot --reboot --expect spike/boot-expect/raspi4b.txt` on the Pi 500+ on 2026-12-28.
- Waiting on Graham: nothing.

## M7-T4 on 2026-12-28, before the build machine was rebooted

This is newer than `checkpoints/M7-T4.md` on the branch.

- Worktree `../m7-t4-diskserver`, branch `spike/m7-t4-diskserver`: 1e87594 is
  the file server on the merged driver. On top are the independent
  reviewer's fixes, NOT committed and perhaps unfinished. Look for
  `spike/reviews/M7-T4.md` there; without a verdict in it, the review is
  to be finished or done again.
- Worktree `../m7-t4-sd0`, branch `spike/m7-t4-sd0`: 65433ad, on 1e87594,
  serves a file system from a second virtio disk in the `virt-8g` boot check.
  To merge into the file server branch.
- On 1e87594: boot checks ok on the three machines; `memfs` and
  `fileserver` suites 100 of 100; Miri ok on `memfs`, `fileserver` and
  `diskfs`. The `diskfs` suite's 100 runs were not finished: one run takes 12 s with
  all processors, and ten at once overload the machine.
- It adds 2.5 s to a boot on `raspi4b`.
- All command checks: 6.3 s in memory; on a virtio disk 31.3 s, 28.5 s
  without a flush a block, 26.1 s with flushes free on the host (one run
  each). Flushing is not the main cost, so it stays. Proposed: no
  block cache in T4; S-29 keeps it.
- Next: finish the review, merge the two branches, gate, stress (60
  `virt-8g`, 40 `virt`, 20 `raspi4b`), merge; then a board check, for which
  Graham reconnects the Pi, and T8.

## How to resume

Read `PLAN.md`, `PROCESS.md`, then the current milestone file. `git log
r9-spike1` shows what has merged. Branches named `spike/m*-t*` are subtasks
in flight.
