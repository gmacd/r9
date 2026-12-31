# Handover (2026-12-28)

For a planner session picking the spike up on another machine. Read
`PLAN.md`, `PROCESS.md`, `STATUS.md`, `milestones/M7.md` and the two
notes in `checkpoints/` first. This file holds what those do not.

## Where things stand

- `r9-spike1`: M0 to M6; M7-T1 (small programs) and M7-T3 (`diskfs`);
  M9's shared memory, windows, screen and scheduler from another
  session.
- `spike/m7-t2-virtio`: the virtio-blk driver and `#S`, reviewed and
  fixed, gate ok. Owed: stress and a second look at the fix round.
  `checkpoints/M7-T2.md`.
- `spike/m7-t4-diskserver`: the file server, work in progress, not
  gated or reviewed. `checkpoints/M7-T4.md`. It will need the driver
  merged under it before its second phase.
- Another session owns M9 (`spike/m9-*`). Do not plan or change M9
  here; rebase onto what it lands.

Order from here: driver stress (60 `virt`, 60 `virt-8g`, 40
`raspi4b`) and second review, merge; decide on a block cache for
`diskfs` (S-29: all command checks on a disk image took 71 s); finish
and review the file server; then M7-T5 to T7.

## How the work is run now

`PROCESS.md` still names the local model as implementer. In practice:

- Opus agents implement, each with a time budget in its brief (30 to
  100 minutes) and an order of importance for what to drop.
- A different Opus agent reviews. For a user-space or host crate it
  writes its own cases from the reference sheet BEFORE reading the
  author's tests, and fixes in place. For kernel code it reads only
  through `git show`, and fixes go back to the author.
- If Opus agents are unavailable, for example if current budget has been
  reached, the local model should be used for coding and review work.
  If Opus agents are available, the local model does narrow second review.
- Briefs say: one worktree, no commit or branch switch, scratch
  outside the tree, every loop bounded, what to verify, what to
  report, "confirm nothing you started is still running".
- Break tests: an author shows each important test failing with the
  code broken; a reviewer redoes some and adds its own.

## Checks and when

- The gate before every merge, on the tree as merged.
- Stress (boot checks repeated, machines side by side) only for
  locking, lifetime, scheduling and interrupt changes, and anything
  new in the boot path: 120 `virt` and 40 `raspi4b`, with `virt-8g`
  when the disk is involved. A failure is never put down to host load
  without a clean rerun on a quiet host.
- A check added to `selftest` runs on every boot: a flaky one fails
  one boot in fourteen for everyone. Three boots of the gate will not
  show it; run the boot check twenty times for a new timing-dependent
  check.
- In boot checks, typed input goes only to a program that reads it.
- Full Miri at each milestone's close; over the changed crates for
  host crates.
- Boot time on `raspi4b` under QEMU is 45 s or more with a 90 s
  limit: measure what a subtask adds; split `selftest` into a quick
  and a full part if it nears the limit.

## Looking in

- Look in on a running agent every 15 to 20 minutes: changed files,
  a boot that has run over three minutes, free disk.
- Stop an implementer that has written nothing in 20 minutes or has
  not passed the gate in 45 past its budget; split or escalate.
- 15 minutes on one bug, then a stronger model.
- Keep the machine awake during runs.

## Standing rules from Graham

- Commits only on `r9-spike1` and `spike/*`. Never `main`.
- Ask before every push to GitHub; an approval covers that push only.
- Do not log into, install on, or push to any other machine unless
  asked for that action.
- Linear is read-only for the spike; issues live in `issues/`.
- No code comments beyond concise doc comments; no plan or issue
  numbers in code; r9's own names; Plan 9's observable behaviour is
  the model, not its code or its bugs; no reflexive `Vec`; few cfgs;
  inline asm for new aarch64 register code.
- Clean room: nothing from other kernels' sources; specifications
  and manuals are read and cited. Plan 9, 9front and Linux are read to
  write a reference document, and r9's code is written from that
  (`PROCESS.md`, Code rules).
- Log reversible decisions in `decisions.md` and go on; ask about
  ones that change architecture or scope.
- Confirmed: Opus is preferred to implement locking and lifetime work,
  but local models can be used if Opus is unavailable; the env
  table stays growable; stat is real 9P2000.

## Hardware

The Pi 500+, its serial probe and the netboot server stay with the
laptop. Last run on the board: the build before the shell passed
`netboot --expect spike/boot-expect/virt.txt` (for the board it is
`raspi4b.txt` now). The shell's typed boot
check has not run on hardware. The board's live device tree is kept
out of git: it holds a serial number and addresses.

## The build machine

Linux, x86-64, QEMU 10.2 against the laptop's 11.2: the gate passes
there. `xtask` finds the toolchain's LLVM tools without help since
36a3bdd.

`cargo xtask test` runs the aarch64 crate's tests there too, under QEMU's user
mode emulation. That needs the packages `gcc-aarch64-linux-gnu`,
`libc6-dev-arm64-cross` and `qemu-user`; it fails and says so without them.
Under `--miri` those tests still run on an aarch64 host only.
