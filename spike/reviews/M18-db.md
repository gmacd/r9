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

**Left as it is, by reading:** when all threads are asleep, `kill` goes to the current one. If that one gets through an exec between the stop and the `kill`, the new program is ended. These last mends were tested, and nobody else has read them.

`quit` with a program that only sleeps had no test, and has one. These faults are noticed by the boot alone: `members` by the pid instead of the memory, and `startstopall` that keeps the hold.

### A fresh read of the last mends (64cf2001, 82ed126e)

Commits 64cf2001 and 82ed126e, read a second time by a reviewer that did not write them (this one), 2026-12-31, at merge 0b5fbe3b. Verdict: approve. Both mends are correct as read, the four new tests are real (each was made to fail against its parent commit), and the one race left as it is is narrow and recoverable; it is assessed below and the reading there is worth keeping.

| # | Finding | What was done or what to do |
|---|---|---|
| 1 | 64cf2001: a trace of one held by a stopall went into a new program or a child of its fork, and a note passed it without a word | The held one is traced for itself alone: `inherited` gives the child no trace, `joined` carries the hold, `leave_for_program` takes the trace and the step back and tells the waiter `process not stopped`, and `is_to_stop` lets a due note stop the held traced one (`trace == No \|\| is_held`). No leak and no lost trace either way: held, the trace ends at an exec; not held, it goes on. Read, and the host test fails without it |
| 2 | 82ed126e: a note due at a breakpoint at a call was delivered on the way to the call, and its handler passed the breakpoint unseen | `leave_break` now steps a due note first (`has_note` leads to `step_once`), so the note is told and its handler begins when all go on with the breakpoints in; `CALL_DONE` keeps the done call from being told as a stop. Read, and the test fails without it |
| 3 | 82ed126e tightened `is_over` so an error is no end, but `next` mapped only `GONE` to none: a process that became another user's (`DENIED`) left `db` to try again for ever at the end of its input and at a hangup | Recorded as finding 1 of the last two commits, tried in QEMU, and mended in 43312b3e: `next` takes `DENIED` for none too, since only one that has its memory for itself can change its user, and `at_end` and `failed` end on `DENIED` with none left. Read in the current code; `it_is_over_when_none_is_left` pins the tightening |
| 4 | The open `kill`/exec race, assessed below | Real, narrow, recoverable. Left as it is, with the scenario made precise and the mend pointed at; if it is mended, it is Opus work |
| 5 | Scope: 82ed126e carries more than its title says — the finding-4 mends (kill by a stopped thread, `is_over`, `CALL_DONE`) travel with the note ordering | The review section the same commit adds to this file records them, so nothing is hidden; a note for the commit style, not a fault |
| 6 | Tests real or tautologies | Real. Both new proc tests were run against 64cf2001's parent (with only the `is_held` visibility tweak the tests need to compile): `a_trace_of_one_that_is_held` fails with `ToEntry` where the mend gives `No`, `a_note_stops_a_trace_of_one_that_is_held` fails with `false` where the mend gives `true`. `a_note_is_told_before_a_call` fails against 82ed126e's parent (`5 step: ls::main+0xc` where the mend gives `5 breakpoint: ls::show+0x0`). The self-test's `check_a_trace_of_one_held` has three ways to fail without the mend — a trace that went into `/boot/bin/sleep`, a traced child that never wrote its `x`, a program left stopped — and its member sleeps so the stop comes before its fork |
| 7 | Docs consistent | proc(3) and `debugging-threads.md` say what the code does: a note stops the held one on the way, a fork's child is not traced, an exec that leaves others ends the trace as it ends a step, and a due note at a breakpoint at a call is told first and delivered by a step. `ratrace` holds nobody, so for it all stays as it was |
| 8 | Locking, lifetimes, wake-ups | The mends add no lock and no lifetime; the stop changes stay within the one hold of the table lock (`ask_all`, `leave_for_program`, `tell`), and the wake paths (`tell_if_still` at a switch, `interrupt_cpu` in `ask_all`) are as they were. A fix of the open race would touch exec, stop and kill under that lock — Opus work by PROCESS.md |

**The open race, read again.** `kill` settles with a `stopall` and a membership check while the current one is still in the old memory. One asleep in the load of an exec counts as still there — the image reads may sleep — so the `stopall` returns as it does for any sleeper. If that one then gets through the rest of its load between the check and the `kill` write, `replace_image` runs: with others left in the old memory it takes the hold back and goes on in its new program, `find` of a stopped thread finds none (it has left the members), and the `kill` goes to its `ctl` — its memory the new one now — so the new program is the one ended, while the old program's others stay held and are left when `db` quits. That state is the one the reference already describes — they stay so, and `startall` or `kill` from the shell ends them — so nothing is lost, only ended beside its intent. Alone in the old memory it keeps the hold, stops in its new program, and the `kill` ends it: it was the whole old program, and none is left behind. The window is a few reads of `/proc` wide, and needs the load to be at its last reads when the `stopall` lands; nobody has seen it, in QEMU or in the hundred rounds of interrupts and hangups. **Leave it as it is.** A re-check of the members before the `kill` write would only narrow the window; the root is that nothing marks a process as replacing its image for the `kill` to refuse, and nothing tells a `stopall` that a member's exec ended under it. That mend touches the exec, stop and kill holds together, and a race no one has seen does not pay for it now. If it is mended, the self-test must force the moment — a member whose exec load sleeps on a pipe, with the `kill` written from the other end — for the host tests' program has no thread that leaves by an exec.

**Verified at 0b5fbe3b, under the gate lock, on a free gate:** `cargo xtask test` (exit 0, 2985 passed, none failed); the two new proc tests and the 19 session thread tests; `cargo test -p debug` whole (72 passed); `cargo xtask clippy --arch aarch64` and `cargo xtask dist --arch aarch64`, both with no warning; and `spike/boot-check.sh virt-modules`, whose `threads: ok` is the self-test's threads check on a booted kernel. The x86-64 and riscv64 builds, the rest of the gate, and the board were not run here. The four new tests were also run against their parent commits in throwaway worktrees, to be sure each fails without its mend.
