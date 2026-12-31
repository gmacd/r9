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

### The mends once more

Commits 6f417628 and f8f1810f, by the same reviewer. Verdict: the kernel's part can be merged, `db` not before findings 1 and 2 are mended. 100 rounds of `db` with interrupts every few milliseconds, and hangups in half of them, left no program stopped and none stuck.

| # | Finding | What was done |
|---|---|---|
| 1 | High. A `step` from the entry of a call, where a `cont` that failed had left a thread, went into the new program of its exec, or into the child of its fork, and left that stopped (tried in QEMU) | A trace of one that is held with all others is for that one alone. Host tests, and a self-test that fails without it |
| 2 | Medium. A note that was due at a breakpoint at a call was delivered without a word (tried in QEMU) | It stops one that is held, and is told. Host tests, and the reviewer's own case in QEMU |
| 3 | Medium. The note's handler passed that breakpoint unseen, as it was left out (tried in QEMU) | The handler begins when all go on, with all breakpoints in. Test, and the same case in QEMU |
| 4 | Low, by reading: `kill` could go to a new program; an error could count as the end of all; a call that was done was told as a stop | `kill` goes by a stopped thread; only an empty list is the end; it isn't told |

Two faults that no test had noticed have one now: a place with a breakpoint that counts as shown, and an entry that counts as standing at a breakpoint. Not noticed by host tests: a `leave` that doesn't look again, a `command` that doesn't go back to its thread, a `startstopall` by the current thread, and a hold after a wait for one.

### The last two commits

Commits 64cf2001 and 82ed126e, by another reader who hadn't seen the reasoning. Verdict: the kernel's can be merged, `db` once finding 1 is mended. What held: 60 notes posted to a thread that comes to a breakpoint at a call again and again were each told once, in six rounds, where the code before told 4 to 6 of them.

| # | Finding | What was done |
|---|---|---|
| 1 | Medium. When the process had become another user's, `db` didn't end after a hangup, nor at the end of its input (tried in QEMU; the second is older) | Such a process counts as gone, since only one that has its memory for itself can change its user. Self-test |
| 2 | Low to medium. `kill` was refused while somebody else waited for the program (tried in QEMU) | It is sent although the stop fails, unless the thread has just left. Host test, self-test |
| 3 | Medium, older. A process that changed its user after a `stopall` still counted as held, so a thread that it started was stopped and nobody started it (tried in QEMU) | The change of user ends that too. The host test for it looks now |
| 4 | Low. `ratrace` on a program that a `stopall` left held doesn't follow its children (tried in QEMU) | Follows from the design. proc(3) says it |
| 5 | Low. The self-test noticed a traced child only sometimes | The member sleeps for longer, so that the stop comes before its fork |

Five faults that no host test had noticed have one now. Not told apart by a host test: a `kill` after the thread has left by an exec, as the tests' program has no such thread.

**Left as it is, by reading:** when all threads are asleep, `kill` goes to the current one. If that one gets through an exec between the stop and the `kill`, the new program is ended: S-99. These last mends were tested, and nobody else has read them.

`quit` with a program that only sleeps had no test, and has one. These faults are noticed by the boot alone: `members` by the pid instead of the memory, and `startstopall` that keeps the hold.
