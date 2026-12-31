# Review: M18, a debugger and threads

## The kernel's part

Commit 54fe06b, by an agent that did not write it (claude-opus-5-6), 2026-12-31. Verdict: not before finding 1 and 2 are mended. The design held: one hold of the table's lock, a waiter in each slot, a look at the rest whenever one leaves. What was changed then was tested, not reviewed again.

| # | Finding | What was done |
|---|---|---|
| 1 | A `step` over the call that starts a member let the new one run free, as only the flag of its parent counted. A breakpoint then ended the whole program (tried in QEMU) | One that joins is to stop when any member is held by a stop of all. Host test, and a self-test that steps a real program over that call and fails without the mend |
| 2 | Naming a member that had left, and still closed its files, had the others go on with nobody waiting (tried in a host test) | It is as good as gone. Test |
| 3 | `startstopall` left an old `step` or trace, which later stopped the program for no reason of its own (tried in a host test) | Both are taken back. Test |
| 4 | A new member that is to stop ran until the next interrupt, and a comment said otherwise (tried in a host test) | An interrupt awaits it as it enters its program. Comment mended |
| 5 | A `start` of one member during a `startstopall` left the others with nobody waiting (tried in a host test) | They are asked to stop. Test |
| 6 | Five faults that no host test noticed | Tests for all five |

**A call that ends while all are stopped** (by reading): registers can be set only once a process is stopped, after its call's result is in place, so none that were set are lost. An older exception is the stop at the entry of a call, where the result replaces x0. A breakpoint is written in one piece while no CPU has a member, else the write fails with `process is running`, and `db` tries again. Data can change, as a `read` that ends fills its buffer.

**The hold of the table's lock** (measured in QEMU on a busy host, three samples each):

| Members | `stop` | `stopall` |
|---|---|---|
| 1 | 1.5 to 3.7 us | 15 to 22 us |
| 4, 3 of them run | 8 to 17 us | 89 to 223 us |
| 117, the table is full, 3 run | 2 to 4 us | 75 to 145 us |

Not checked by the reviewer: real hardware, the other architectures, the counts of instructions, findings 2, 3 and 5 in a booted kernel, and a debugger's write to data beside a member's copy of the same page.
