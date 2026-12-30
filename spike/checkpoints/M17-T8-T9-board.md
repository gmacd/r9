# Breakpoints, steps and `db` at the Pi

For a later session, not the one of `next-board-session.md`: about 10 minutes, on a kernel that has T8 and T9. It goes well with `S-93-board.md`. Each step can be skipped. Nothing here was tried on the board; what is typed in step 2 was typed in QEMU, with the same answers.

**Why at the Pi:** a breakpoint is an instruction that is written into a program. The processor must drop the old one from its instruction caches, on all four CPUs. QEMU has no such caches, so a mistake there shows only here. Single steps depend on two registers whose values after a reset QEMU can't show either.

## 1. The self-test (3 minutes)

Start the kernel by step 1 of `next-board-session.md`, with its `--expect`.

- **See:** `netboot: ok`, and in the log the lines `breaks: ok`, `steps: ok` and `db: ok`.
- **If `breaks` fails or hangs:** the caches are the first suspect. If `steps` does: the OS lock or a debug trap that the firmware left set (`init_cpu` in `trap.rs`, and `l.S`).

Then more of the same, with other load beside it. It ends by itself, and the last line is empty when all is right:

    selftest crowd; echo $status

## 2. `db` on a program that runs (4 minutes)

In the shell. The second line is the number of the program, which goes into the third:

    while(~ a a) x=a &
    echo $apid
    db <number>

Then at `db>`, a line each:

    break assign
    cont
    stack
    step 3
    cont
    delete
    cont

- **See:** after each `cont` but the last `breakpoint: <rc::shell::Shell>::assign+0x0`, at once; after `stack` a line for each function, down to `_start`; after `step 3` the line `step: <rc::shell::Shell>::assign+0xc`.
- The last `cont` gives no prompt, since the program runs. Type Ctrl-C: `stop:` and a place.

This in turn, with a `delete`, shows the caches: a breakpoint that is taken out must not stop the program any more, and one that is put in again must. Ten times, by this line in the shell after `quit`:

    { for(i in 1 2 3 4 5 6 7 8 9 10) { echo break assign; echo cont; echo step 200; echo delete } } | db <number>

- **See:** ten times `breakpoint:` with `assign+0x0` and a line `step:`, and no line `ended`.
- At the end: `echo kill >/proc/<number>/ctl`

## 3. What it decides

- All as above: the open point of `reviews/M17-T8.md` is closed.
- The program ends with `breakpoint`, or runs past one: the log, the number of the round, and whether `selftest crowd` failed too. T8 and T9 stay on their branch then.

## Done, 2026-12-30

At 153195e, by network boot, while nobody was at the Pi. Step 1: `netboot: ok` 11 times of 11; `selftest crowd` 100 times without a failure, 0.4 s each. Step 2: every answer as in QEMU; the ten
rounds gave ten `breakpoint:` lines at `assign+0x0`, ten `step:` lines and no `ended`, and the program still ran after.
