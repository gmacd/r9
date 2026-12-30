# Review of the neighbours self-test and the record of a call (M18)

Merged tree 4f470e7, branch be5a264. My cases are in `/home/dev/code/r9/integrate10/target/scratch/review-m18-cases.txt`, written after I had read only the two reviews.

**Verdict**
- **A: can be merged.** I found no false failure and no hang. Two gaps are in what it tells: it can check little and still say `ok`, and one branch is never tested.
- **B: right.** The change keeps the behaviour. No wrong or old call can be shown.
- **C: nothing of the code was lost** on either side. One small case of a test went.

## Findings, worst first

1. **A, low to middle: on a busy host the test checks almost nothing and says `ok`** (tried). `aarch64/src/neighbours.rs:157,161,210`.
   - All waits end after 100 µs, and then the round goes on without the check. That is right, as otherwise it would fail falsely.
   - With QEMU bound to one host CPU, 0 to 4 pages were moved under a reader. On a free host it is 1268 to 1279 of 1280.
   - The `Fork` rounds have no count at all, so nobody sees when `DONE` came too late for them (line 157).
   - No file in `spike/boot-expect` looks at a count.
   - Mend: count the `Fork` rounds in which `DONE` came in time, and print that. Let one check on a quiet host, or the one on the Pi, ask that both counts are not 0. Don't assert it in the kernel.
2. **A, low to middle: two CPUs never take a page over** (read). `aarch64/src/aspace.rs:797-801`, `neighbours.rs:75`.
   - Both children live until after the writes, so each page always has another holder, and `own_page` always copies.
   - The branch that only changes the permission and flushes is never met by two neighbours. If its flush reached only its own CPU, this test wouldn't notice. From T4 on that branch is common, after each child that ends.
   - The comment "copied or taken over" is therefore wrong, and `smp-audit.md:194` doesn't name the gap.
   - Mend: a fourth sort, in which the children are freed after the fork and before both write. The second must read each page first, so that it has the old translation. Or name the gap in `smp-audit.md`.
3. **A, low: its time grows on a busy host** (tried).
   - From the line of the fork self-test to its own it takes 0.2 to 0.4 s on a free host.
   - With 4 CPUs on one host CPU it is 4 to 5 s, and 11 s with four busy loops beside it.
   - It is no hang, but the last review saw `virt-selftest` take 68 to 72 s of its 90 s.
   - Mend: end the rounds after some 2 s, and print how many were done.
4. **A, low: "pages owned" counts too much** (tried and read). `neighbours.rs:289`.
   - It counts each `Yes` of `own_page`, also when the neighbour had already copied the page.
   - At most 3840 + 1280 = 5120 pages can be copied, but the line says 5346 to 5502.
   - Mend: say "faults of a write".
5. **B, low: no test asks that the record is not made for an untraced process**, which is the point of ff19af8 (read). `port/src/proc/stop.rs:739`.
   - Mend: a closure that panics, or sets a flag, in the untraced cases.
6. **B, nit:** `port/src/proc/calls.rs:48` has a line of more than 100 characters.
7. **C, low: a test case went in 9e1ad9e** (read). `user/selftest/src/steps.rs`.
   - One side had `db` follow an exec with no breakpoint set, and stop at `_start+0x0`. The merged test always sets `break main`.
   - All its other checks are there, and the one for old names is as strong.
   - Mend: one more `db` run with `cont`, `stack`, `kill`.

## What holds

**A**
- **CPUs** (tried): 3 boots each with 1, 2, 3 and 4 CPUs passed. So did 3 each with 2 and 4 CPUs on one host CPU, and one each with four busy loops beside.
- **No hang** (read): the only waits without a limit are `meet` and the loop in `follow`. Both yield with interrupts on. The others end after 100 µs, so interrupts are masked for some 1.6 ms at most, when the host runs the CPU.
- **No false failure** (read): each check follows from a release and an acquire, or from `meet`. A late partner only leaves a check out. The 1000 faults can't be used up, as each further one needs another move. The memory count is safe, as `wait` returns only when a child has given all back.
- **The sorts** (read, for faults on the copying path):
  - `Fork` shows a writable translation that stayed after a fork. Nothing in between flushes the other CPU, as `make_child` makes the tables beforehand.
  - `Race` shows a page copied twice, by a lost word.
  - `Chase` shows an old translation, by the program's way and the debugger's in turn.
- **The count of moved pages is honest** (read). It needs the old value read before, the first's write having faulted after that, and the new value read. The second writes no page until it has read them all, so only the first can have moved it. On one CPU it is 0, as `smp-audit.md` says.

**B**
- **Asked for during a call** (tried at the shell): with a `sleep` that ran untraced, `syscall` was empty before and after `stop`, and `startsyscall` failed with "process not stopped". After the call it stopped at the next one, with the right record.
- **Why** (read): a trace can be set only on a stopped process, and that passes `before_user`, which sets the mark again. A `start` meanwhile can only take it back, and `is_to_stop_at` looks again under the lock.
- **Fork and exec** (read): a child of a traced process gets the mark and no record, and `proc_start` calls `before_user` before its first instruction. An exec keeps its record to the end of the call, and its path is not read from the new memory.
- **Old records** (read): `next_step` clears the record at each return to the program, and a new process starts with none.
- **The state without the lock is sound** (read): `mach().traces` is an atomic that only its own CPU uses, with interrupts masked from there to the next call.
- **Other users** (read): only `/proc/n/syscall` reads the record, and only aarch64 calls `proc::call`.

**C**
- I compared the lines that each side added or removed with both merges. Beyond finding 7, only lines that had to change are missing. `text.rs` differs on purpose: it takes the memory that the process has now.
- `/proc/n/mem` checks the user first and then the number of the memory, for reads and writes (read). The two are separate holds of the lock. I found no way to use that: a process that changes its user is closed to all but the host's owner until its next exec, and that gives it other memory.
- `become_user` compares `space`, so it also refuses while memory is shared.

`virt-selftest` passed, with `traces: ok`, and so did the 21 host tests of `proc::stop`.

## Not checked

- The Pi, raspi4b, virt-8g and virt-typed, Miri, clippy, and the whole test suite.
- That the faults are really noticed: I broke no sources, so that is by reading and by the author's figures.
- The 724 and 865 instructions of a null call.
- The changes under `spike/` in both merges.

My worktree had no changes and is removed. I changed no tracked file.

## What was done (by the author)

Nothing in the round that merged it. With T4:

| # | What was done |
|---|---|
| 1 | The writes that fault during a fork are counted and printed. No check asks that a count isn't 0, as a busy host can make it so |
| 2 | A fourth sort of round, in which the children have ended before both write. QEMU passes without the flush; the Pi has to tell |
| 3 | No round begins after 2 s, and the line says how many there were |
| 4 | It says "writes faulted" |
| 5 | A test has a call that nobody traces fail if it is recorded |
| 6 | Mended |
| 7 | The case is there again |
