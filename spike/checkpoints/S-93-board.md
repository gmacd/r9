# The spin lock at the Pi: before and after

For a later session, not the one of `next-board-session.md`: about 10 minutes, with the card slot empty and the network cable in. It can be skipped. Nothing here was tried on the board.

It shows whether the lock of decision 93 is as good on the Pi as the one before, where all four CPUs always run.

**Before, on the build machine:** two worktrees, one at the commit "The boot prints how long CPUs wait for a lock", which has the old lock, and one with the new lock.

**At the Pi:** start each kernel by the command of step 1 in `next-board-session.md`, without the lines of `--expect` and `--fallback`, and with `--console`. In the shell, three times:

    selftest cost

Then Ctrl-], and keep `target/netboot-uart.log` of each under its own name.

- **See:** a line `lock: 4 cpus take it 80000 times in ... us` at the start, and three lines `cost:`.
- **What it decides:** the longest wait and `cost:` should be about the same for both. If the new lock's longest wait is several times that of the old, tell so: decision 93 is then open again.
