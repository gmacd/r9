# Review: M5-T7d, exec loads from the Chan in pieces

Implementer: claude-opus-5-6. Reviewer: a separate claude-opus-5-6
agent, read-only; nothing built or run; the panic in 1 is derived from
source, not reproduced.

1. BLOCKER — a data segment at address 0 panics the kernel: the copy
   into the new space is `copy_nonoverlapping` to a null destination.
   The same cause is older and easier to reach: user text is linked at
   0, `check_range` allows 0, so `pwrite(fd, 0, 1)` panics a debug
   kernel. Decision 21: user space starts at 64 KiB.
2. BLOCKER on hardware — nothing synchronises the instruction cache
   after the kernel writes a program's text (exec, the rfork copy,
   zeroed text). A reused page can run stale instructions. The Pi 500+
   boots prove little: the page allocator is next-fit, so a text page
   is reused only after the scan has been round all of RAM.
3. NOTE — a read that returns more than asked is trusted.
4. NOTE — the entry point is not checked, and fails after the point of
   no return.
5. NOTE — a segment is mapped whole, interrupts masked, before any of
   it is read: a tiny file can declare all of RAM, and a silent server
   can pin it.
6. NOTE — a killed exec keeps reading to the end of the program.
7. NOTE — the exec test cannot see a reference leaked at entry.
8. NOTE — the fake address spaces never fail to make one and ignore a
   double free.
9. NOTE — too many segments and a stack overlap are found late, with a
   misleading text.
10. NOTE — `check_access`'s reason for refusing OEXEC is out of date;
    the refusal must stay (exec must never read a claimed connection).
11. NOTE — the ELF magic is not checked; `Image for Arc<Chan>` could be
    for `Chan`; a wrong doc.

Sound by reading: the checked arithmetic on every header field, W+X
refused, overlaps refused, short reads and early end of file, every
failure path freeing the space, nothing global left from the old lock,
128 address spaces being enough (16 bytes each).

Verdict: changes requested

## Round 2

Reviewed the committed fix `git diff HEAD~1 HEAD` (5549353, parent
0f97516), read-only: nothing built or run, no source file touched. All
three items check out and every round-1 finding is addressed; no new
finding, so nothing is marked BLOCKER or NOTE below.

A: user space from UZERO — OK. `check_range` (port/src/umem.rs:68-85)
refuses a wrapping range with `checked_add` and any `addr < UZERO` even
when a segment holds it — the test at umem.rs:167-175 pushes a segment
over 0 and refuses 0 and `UZERO - 1` — and a zero length passes the check
but `copy_in`/`copy_out` return before touching memory (umem.rs:23-25,
40-42), so no copy can have a null or low destination. Every syscall
user-memory path goes through those copies. `brk_move`
(port/src/segment.rs:217) refuses an end below `bss.base.max(UZERO)`, at
or above the stack, or above `USTKTOP`. The ELF parse refuses a segment
below UZERO or past USTKTOP before any space is made (tested at
port/src/proc/tests/load.rs:247-249 with USTKTOP, 0 and `UZERO - PAGE`),
and the machine refuses the same range in `arch_aspace_map`,
`arch_aspace_unmap`, `arch_aspace_copy_in` and `arch_aspace_fill_text`
(aarch64/src/aspace.rs:195, 254, 360, 425), each with `checked_add` on
the end. The rfork copy walks only what the kernel mapped, all at or
above UZERO, and the trap path never dereferences a user address: a fault
only formats FAR and ELR (aarch64/src/trap.rs:390-418) and every
non-SVC exception from EL0 ends the process, so no fault handler can be
made to touch a low address. User text now links at UZERO
(user/lib/user.ld:13) and the re-encoded self-test constants decode to
the 64 KiB base — checked by hand: the `exits` message address is
`movz`/`movk` for 0x1_1fea, the bad-pointer test loads 0x90000 above the
segments, the text-write test stores to UZERO itself. No path accepts an
address below UZERO, and none can be made to by arithmetic overflow or a
zero length.

B: instruction cache — OK. `clean_text` (aarch64/src/aspace.rs:81-97)
reads CTR_EL0 and takes the line as `4 << (ctr >> 16 & 0xf)`: DminLine is
bits 19:16, log2 of words, so the line is 4 shifted left by it bytes —
correct. The loop from `start & !(line - 1)` stepping by the line covers
the line holding the first byte through the line holding the last byte,
then `dsb ish` and the mark. Every kernel write to an executable page
passes through it: zeroed text in `arch_aspace_map` (aspace.rs:215-219,
zeroed before the clean), exec text in `arch_aspace_fill_text`
(aspace.rs:435), the rfork copy in `copy_user_subtree` (aspace.rs:615-617,
for the `!entry.uxn()` pages); `arch_aspace_copy_in` can never write a
text page because it demands read-write leaves, and text is read-only.
The mark cannot be set with interrupts on: all three call sites mask —
`arch_aspace_map` masks itself (aspace.rs:199, 227), `arch_aspace_fill_text`
takes its masking from its two callers, which both mask
(port/src/proc/exec.rs:328-338, aarch64/src/main.rs:682-684), and the
rfork copy runs under the `COPY_RECORDS` IrqLock — and it is cleared only
in `arch_aspace_switch` inside `splhi`/`splx` (aspace.rs:699-703), so
preemption cannot sit between the set and the clear. A kernel process
that never switches never runs user instructions and leaves the mark set
harmlessly for the next user entry to invalidate. Every way into user
mode passes `arch_aspace_switch` — the scheduler switches the space before
the context switch (port/src/proc/sched.rs:322-325) and the exec syscall
switches it itself before entering (port/src/syscall/exec.rs:63) — and the
invalidation there is `ic ialluis; dsb ish; isb` (aspace.rs:103-111):
inner-shareable, sound under the one-CPU assumption the module documents
(aspace.rs:59-61, 445-447).

C: exec loading — OK. `read_some` checks `is_dying()` after every read
(port/src/proc/exec.rs:69-71) and refuses a count over the buffer (line
74); the test kills the exec at each of seven reads and checks nothing of
the load is left (port/src/syscall/tests/exec.rs:160-188). Every error
after `aspace_make` in `load_image` goes through `discard_aspace` exactly
once (exec.rs:119-125), and the exec syscall frees the loaded space too
when `current_fds()` fails after the load (port/src/syscall/exec.rs:54-57);
the fake space panics on a double free (port/src/testspace.rs:50-57) and
the tests assert spaces, pages and heap back to baseline on every failure
(load.rs:150-165). No page is mapped before its bytes arrive:
`fill_segment` reads into the buffer first, maps only up to the page end
of the bytes it holds, then fills (exec.rs:302-318), and the space is
installed only by `replace_image` after the whole load succeeds, so no
other process can see a half-built image — watched read by read by the
`Watched` test (load.rs:323-358). The entry-in-text check and the layout
checks (page start, stack overlap, segment count) all run before
`aspace_make` (exec.rs:110-112, 243-265), proven by tests run with zero
free spaces (load.rs:280-300).

Round 1's findings 1-11 all check out as fixed: UZERO everywhere (1), the
icache sequence (2), the over-read refusal (3), the entry check before the
point of no return (4), incremental mapping (5), the killed check (6), the
entry-leak test `an_exec_holds_nothing_at_the_entry`
(port/src/syscall/tests/exec.rs:144-156) (7), fake spaces that can run out
and panic on a double free (8), early layout checks with clear errors (9),
the `check_access` doc that keeps the OEXEC refusal with its reason
(port/src/chan.rs:356-362) (10), and the ELF magic check together with
`Image for Chan` carrying its corrected doc
(port/src/syscall/exec.rs:9-15) (11).

Verdict: approve

## Round 3

Planner. All eleven findings fixed by the implementer (claude-opus-5-6);
round 2 (qwen-4) confirmed by reading that no path takes a user address
below 64 KiB, that every executable page the kernel writes is cleaned,
and that every failure frees the new space once. A follow-up took the
loader's frame from 2528 to 992 bytes and made the build track the user
linker script.

Checks: the gate on the branch rebased onto r9-spike1; stress on the fix
round, virt 40/40 and raspi4b 39/40, the one failure a host tool stuck in
the macOS loader before QEMU started (the boot check now gives it a
timeout); the port suite 100 times, 3 failures, all the
order-dependent mount device test that the stack branch fixes.

Not verified: the instruction-cache work, which QEMU cannot show; exec
from a mounted server on a booted kernel (waits for the ramfs server).

Filed: S-20 (a large free or map still masks interrupts; a big program
cannot rfork), S-21 (text is not shared between processes). S-5 is done.

Verdict: approve (planner, claude-fable-5-2)
