# Review: M5-T3b, system calls with interrupts enabled

Reviewer: claude-opus-5-6, read-only, commit 6fa23e2. No builds or QEMU;
the debug kernel in `target/` was disassembled. Findings 1 to 4 come from
reading the code and were not reproduced. The planner read the code for
findings 1 and 2 and agrees with both.

1. BLOCKER — a second contended QLock acquire hangs or panics
   (`port/src/qlock.rs:91-112`). When the head waiter takes the lock and
   was the last waiter, `head` becomes 0 but `tail` still names it. The
   next waiter links itself behind that stale pid and never becomes head;
   `release` sees `head == 0` and wakes nobody. If the stale pid has
   exited, `slot_of(inner.tail).expect(..)` panics. Older than this
   commit, but `EXEC_BUF` could not be contended while exec ran masked.
   Fix: clear `tail` when the new `head` is 0; a unit test that contends,
   drains and contends again; an init check with concurrent execs.

2. BLOCKER — a killed process is ended wherever it was switched out
   (`port/src/proc/sched.rs:223-251`). `pick_next` ends any dying process
   it pops. That can now be any preemptible point in a system call: its
   kernel stack is discarded without unwinding, so a held `EXEC_BUF` or
   `READERS` stays held, and buffers, Chan references and a half-built
   address space leak. `kill`'s only caller today is the boot self-test.
   Fix: remove the dying check from `pick_next`; check `dying()` after
   `preempt_check()` on the IRQ path from EL0 and in `proc_start`.

3. BLOCKER — last Chan references are still dropped with interrupts
   masked (`exit.rs:8-14`, `sched.rs:237-239`, `trap.rs:460-464`).
   `user_died` drops the descriptor group and current directory masked
   from the trap path; `pick_next` drops them in the scheduler with no
   current process; and `die()` sets Zombie before the drops, so a close
   that sleeps would overwrite that state and lose the process. Harmless
   while every close is a no-op. Fix: take the group and directory out of
   the slot under the lock, enable interrupts, drop them, then `die()`
   and `sched()`.

4. BLOCKER, older — every successful exec leaks a reference to the
   descriptor group (`syscall/exec.rs:57-70`): the cloned `Arc<FdGroup>`
   is live when `enter_user_args` leaves for good. The group's files then
   never close at exit. Fix: drop it after `close_flagged`.

5. NOTE — allocation failure panics the kernel (`syscall/file.rs:203,
   248`; `syscall/exec.rs:85, 107`). Sizes are bounded at 8 KiB per call.
   Fix: allocate fallibly in pread and pwrite and return an error; in
   exec the sizes are constants, so use fixed arrays (the pair bytes in
   `ExecBuf`, the slice table on the stack: exec is then about 5.4 KiB).

6. NOTE — exec calls `aspace_switch` with interrupts enabled, against its
   contract (`syscall/exec.rs:65`; `aspace.rs:639-665`). In one window a
   kernel process picked next skips its TLB flush. Fix: mask inside
   `arch_aspace_switch`, as the other address space operations do.

7. NOTE — long calls still hold off the tick. A console write prints up
   to 8 KiB in one hold of an IrqLock, busy-waiting on the UART: about
   0.7 s at 115200 baud on real hardware. `rfork` copies the whole space,
   2 MiB stack included, under an IrqLock. The new init check would
   probably pass without this commit. Fix: print in small chunks per lock
   hold; file the rfork copy as an issue; correct the commit message.

8. NOTE — Chan offset updates are no longer atomic between sharers
   (`syscall/file.rs:202-284`). Fix: reserve the offset under the lock
   before a write and do `SEEK_CUR` in one hold, as Plan 9 does (from the
   reviewer's memory, not looked up).

9. NOTE — a panic inside a system call no longer stops the kernel
   (`aarch64/src/runtime.rs:14-18`): the handler loops unmasked, so the
   tick preempts it. Fix: mask first in the panic handler.

10. NOTE, older — a failed exec or rfork can kill the caller instead of
    returning -1: `arch_aspace_free` leaves TTBR0 walks disabled and the
    failure paths return to user mode without reloading the caller's
    space. Fix: switch back to the caller's space after the free.

11. NOTE — stale docs on the dying mark (`proc/mod.rs`, `exit.rs`) and on
    the `IOUNIT` buffer (`file.rs`).

Checked and found sound: nothing re-enables interrupts between the mask
and `eret`; every enter-user path masks before writing `ELR_EL1`,
`SPSR_EL1` or `SP_EL0`; Proc fields go through the table lock; user
copies are safe across preemption; the console ring keeps one consumer;
16 KiB of kernel stack is enough (exec 4.4 KiB, one nested IRQ about
1 KiB).

Not checked: the gate and stress results, x86_64 and riscv64, hardware.

Verdict: changes requested

## Round 2

Reviewer: Qwen4 35B-A3B, read-only, working tree on `spike/m5-t3b-irq`
against HEAD 6fa23e2; `spike/agent.sh` ignored. Ran `spike/gate.sh` — it
passes: fmt, dist and clippy on aarch64, x86-64 and riscv64,
`cargo xtask test`, and the boot checks for raspi4b, virt and virt-8g, the
last three running init to completion with the two new checks, so the new
paths run under emulation. No stress. Read the whole diff and the code
around it.

The fix diff addresses all eleven round-1 findings. The four BLOCKERs are
fixed correctly, each with a regression test: the QLock stale tail is
cleared when the last waiter dequeues itself (`port/src/qlock.rs:99-101`),
re-contended by `a_drained_queue_takes_waiters_again` and by the
concurrent-exec init check; `pick_next` no longer ends a dying process,
which now runs on to its next return to user mode and is ended by
`end_if_killed` at the four documented points, so a killed process unwinds
and releases any lock it holds (`port/src/proc/sched.rs:218`,
`aarch64/src/trap.rs:451` and `:464`, `port/src/syscall/exec.rs:78`,
`port/src/proc/sched.rs:138-146`, test `port/src/proc/tests.rs:495`); the
descriptor group and cwd are taken out of the slot in one hold of the table
lock and dropped with interrupts enabled before `die` marks the process, so
a sleeping close can no longer overwrite the dead state
(`port/src/proc/exit.rs:12-37`, test `port/src/proc/tests.rs:516`); and
exec drops the `FdGroup` reference after `close_flagged`
(`port/src/syscall/exec.rs:71-72`). The NOTEs are fixed too: fixed arrays
and a fallible bounce buffer replace the panicking allocations;
`arch_aspace_switch` masks across the load and the record of it
(`aarch64/src/aspace.rs:643-651`); the console prints in 64-byte chunks
under a sleeping `WRITERS` lock with a per-chunk `IrqLock`, so the tick is
free between chunks (`port/src/cons.rs:123-140`, `port/src/devcons.rs:50-62`,
test `port/src/cons.rs:468`); Chan reads serialise on a `reading` QLock
held across the device call and writes reserve their range under the state
lock, lock order consistently `reading` then `state` with no inversion
(`port/src/chan.rs:105-145`, test `port/src/chan.rs:240`); the panic
handler masks first (`aarch64/src/runtime.rs:15-17`); and the failed exec
and rfork paths free the half-built space and reload the caller's own
(`port/src/proc/fork.rs:156` and `:209`, test
`port/src/proc/tests.rs:549`). The new order-based preemption check is
sound: the child shares its maker's descriptor table
(`port/src/proc/fork.rs:195-196`), so it can exit only if the tick
preempts it and the maker wakes and closes the fd — it cannot pass for the
wrong reason, and it hangs without preemption. The two gaps left are
NOTE-level.

Round-1 findings, one line each:

1. Fixed — `port/src/qlock.rs:99-101`, test `:286`, init check
   `user/init/src/main.rs:841`.
2. Fixed — `port/src/proc/sched.rs:218`, `aarch64/src/trap.rs:449-451`,
   test `port/src/proc/tests.rs:495`.
3. Fixed — `port/src/proc/exit.rs:12-37`, test
   `port/src/proc/tests.rs:516`.
4. Fixed — `port/src/syscall/exec.rs:71-72`.
5. Fixed — `port/src/syscall/exec.rs:13-26`, `port/src/syscall/file.rs:230-235`.
6. Fixed — `aarch64/src/aspace.rs:643-651`.
7. Code fixed, tracking missing — console chunking done; the rfork copy is
   unfiled (new finding 2).
8. Fixed — `port/src/chan.rs:105-145`, test `:240`.
9. Fixed — `aarch64/src/runtime.rs:15-17`.
10. Fixed — `port/src/proc/fork.rs:156` and `:209`, test
    `port/src/proc/tests.rs:549`.
11. Fixed — the dying-mark docs in `port/src/proc/exit.rs` and the
    `IOUNIT` docs in `port/src/syscall/file.rs` are updated and accurate.

New findings:

1. NOTE — the tick check dropped the brief's overrun assertion
   (`user/init/src/main.rs:499` and `:557`; brief
   `spike/milestones/M5.md:311-314`). The brief has the sleeping child
   "check by `nsec` that no sleep overran by more than 30 ms, exiting
   `late` if one did." HEAD did this; the diff removed the nsec
   measurement and the `late` exit, with the remark that a host stall under
   the emulator looks the same as a tick that did not run. The qualitative
   guarantee survives — a dead tick still hangs the check, because the
   maker's `sleep(10)` and the preemption check's close both need the tick
   — but the quantitative bound, the exact regression class this milestone
   targets (a tick held off under load), is no longer asserted. The
   rationale is plausible, yet this removes an explicit brief requirement
   that HEAD met. Fix: restore the overrun check, possibly with a larger
   documented threshold, or get planner sign-off on the deviation and
   record it.

2. NOTE — finding 7's "file the rfork copy as an issue" was not done
   (`aarch64/src/aspace.rs:408`, `:421-423`, `:438`). `arch_aspace_copy`
   still masks interrupts across the whole copy under the `COPY_RECORDS`
   `IrqLock`, holding off the tick for the copy's length — a
   memory-bandwidth delay, minor beside the 0.7 s console delay that is
   now fixed — and nothing under `spike/issues/` tracks it. Fix: file the
   issue as the round-1 fix named, or record why it is no longer needed.

Verdict: approve

## Round 3

Planner: the timing assertion in the tick check was removed on my ruling
(no fixed time margin inside QEMU; see PROCESS.md), and the older
preemption check is now order-based. The rfork copy is S-7; the other open
items are S-6, S-8 and S-9. Fix round by claude-opus-5-6, with each of
findings 1, 2 and 4 shown failing with its fix removed. Gate ok, virt
120/120 and raspi4b 40/40 in the fix agent's run and again in mine.

Verdict: approve (planner, claude-fable-5-2)
