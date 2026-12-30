# Review: virt in two boots, and the checks' files on the disk

Commit 7589908, by an agent that did not write it (claude-opus-5-6), 2026-12-30. Verdict: merge, no
blockers. What was changed after it was tested, not reviewed again.

| # | Finding | What was done |
|---|---|---|
| 1 | When QEMU died while keys were due, the check failed without a word and left files | It says so, and ends at once |
| 2 | An unknown machine or a wrong kernel left an empty file | Fixed |
| 3, 4 | A file's old name in `HANDOVER.md`, and stale comments | Corrected |
| 5 | macOS's `mktemp` ignores `TMPDIR` without a template | It gets one. Not tried on a Mac |
| 6 | A signal during the probe for room left 100 MB | Removed then |
| 7 | `kill -9` of a check leaves its QEMU | Left: nothing can clean up then |
| 8 | A new machine could be missing from the gate's list | The gate reads the directory, as before |
| 9 | Five machines at once can run out of time on a busy host | They did, in 2 of 10 rounds: the gate takes one after another |
| 10 | The other look at the windows' memory had the same race | It waits too |
| 11 | That check sees names, not memory without a name | Left: `halt` checks all memory |
| 12 | The same machine given twice writes to one file | Left |

After the review, a check that looked for a window by its place was made to pass over windows that are
closing, and the gate was put back to one machine after another.

## Second review

Of what was changed after the first (7589908..1ffa215) and the merge 7316f0b, by another agent (claude-opus-5-6), 2026-12-30.
Verdict: merge, no blockers, 6 notes, all fixed. These fixes were tested, not reviewed again.

| # | Finding | What was done |
|---|---|---|
| 1 | A QEMU that ends right after the last line failed a good boot | The last line is looked for first, and again. Tried with a program in QEMU's place, 4 of 4 |
| 2 | The gate took any `virt-s*` or `virt-t*` for a half of `virt`, and passed with no machine at all | The two names, and a list that must not be empty |
| 3 | A message could go to an old window in the same place that is still closing | It waits until there is one window alone |
| 4, 5 | Any error of `wctl` counted as "gone"; an error didn't name the file | Both corrected |
| 6 | Programs started later ignored SIGPIPE too | Undone after the loop |

16 of 16 boots of `virt-selftest` passed after that, four at a time.
