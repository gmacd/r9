# The spin lock at the Pi: before and after

For a later session, not the one of `next-board-session.md`: about 10 minutes, with the card slot empty and the network cable in. It can be skipped. Nothing here was tried on the board.

It shows whether the lock of decision 93 is as good on the Pi as the one before, where all four CPUs always run.

**Before, on the build machine:** two worktrees, one at the commit "The boot prints how long CPUs wait for a lock", which has the old lock, and one with the new lock.

**At the Pi:** start each kernel by the command of step 1 in `next-board-session.md`, without the lines of `--expect` and `--fallback`, and with `--console`. In the shell, three times:

    selftest cost

Then sound, with eight programs that compute beside it. QEMU has no sound for r9, so only the Pi can show this:

    for(i in 1 2 3 4 5 6 7 8) { while(~ a a) x=a & }
    cat /dev/audiostat
    tone 440 20
    cat /dev/audiostat

Then Ctrl-], and keep `target/netboot-uart.log` of each under its own name.

- **See:** a line `lock: 4 cpus take it 80000 times in ... us` at the start, and three lines `cost:`. The number after `gaps` before and after the tone.
- **What it decides:** the longest wait and `cost:` should be about the same for both, and the new lock should have no more gaps than the old. If the new lock's longest wait is several times that of the old, tell so: decision 93 is then open again.
