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

Not checked by this reviewer: real hardware, the other architectures, the counts of instructions, findings 2, 3 and 5 in a booted kernel, and a debugger's write to data beside a member's copy of the same page.

## The mends, and `db`

Commits edf42e7b to cd292099, by another agent that did not write them (claude-opus-5-6), 2026-12-31. Verdict: neither before findings 1 to 4 are mended.

| # | Finding | What was done |
|---|---|---|
| 1 | High, kernel. When a `startstopall` was cut short, as by a kill of `db`, all were to stop, but one that joined then ran free. In 5 of 12 rounds in QEMU its breakpoint ended the program | They are held as by a `stopall`. Host test and self-test, both fail without it |
| 2 | High. A thread that was stepped over its exec stayed stopped for ever in its new program | The kernel takes the step back when the exec leaves others. Host test and self-test |
| 3 | High. A `cont` from a breakpoint at a call that waits for another thread never came back, as it did the whole call with the others stopped | The thread only comes to the entry of the call, and all go on from there. Host test, and a self-test with a pipe |
| 4 | Medium. `regs` of a sleeper right before a breakpoint counted as shown there, so it passed that unseen | Only what is stopped is shown. Test |
| 5 | Medium. When a thread execed between two calls of `db`, that could read or stop its new program | Files count only if the thread is still in the open `members` after that. By reading: no test has the moment |
| 6 | More than 16 threads were told of more than once | There is room for as many as there are processes. Test with 100 |
| 7 | `step` did not say that it was of another thread, as the last had left | It does. Test |
| 8 | The end of a sequence that `db` had put a breakpoint at was told as one | It isn't. Test |
| 9 | A `cont` that failed changed the current thread without a word | It stays, and the message has the thread. Test |
| 10 | By reading: `db` ended when only another thread was gone; a second hangup made it leave breakpoints in; the list of threads could be cut between two reads | It ends when none is left; it tries until that is done; one read has all |

`quit` with a program that only sleeps had no test, and has one. These faults are noticed by the boot alone: `members` by the pid instead of the memory, and `startstopall` that keeps the hold.
