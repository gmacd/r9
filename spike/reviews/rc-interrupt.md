# rc: a ^C just before a program starts

Reviewed at 5d0371a by an agent that didn't write it. Verdict: merge. It covers every moment from the shell's last look to the program's `exec`.

| # | Severity | Finding | Outcome |
|---|---|---|---|
| 1 | medium, older | `wait` loses a ^C that comes after the last look: 10 of 1092 with the fix, 12 of 915 before | `wait` looks once more just before the call. That narrows it, and doesn't close it: 1 of 1288 after, but 0 of 664 before in the same run, so no gain was shown. In the docs |
| 2 | low, older | With `fn sigint`, a ^C just before a program starts runs the function only when the program is over | left, in the docs |
| 3 | - | On a busy host 7 of 13,000 tries still failed; the whole machine stood still for seconds, with all CPUs at the lock of the processes | not rc's; for the SMP work |
| 4 | low | Only half of the fix had a test | a test for a note at the start itself; `user/rc` is tested only on QEMU |

What was changed after the review, the look in `wait` and the tests, was not reviewed again.
