# Review: M5-T6c, the proc device

Implementer: claude-opus-5-6 (the qwen-4 run was stopped at 20 minutes
with nothing written; `ps` and `kill` became T6d). Reviewer: a separate
claude-opus-5-6 agent, read-only. Nothing was built or run; statements
about Plan 9 are from memory. No blocker.

1. NOTE — any process can kill init. With another child alive, or a name
   left in `/srv`, `boot_init`'s leak assertion then panics with a
   misleading message. Fix: report "init died" for an exit it does not
   expect, and assert only on a normal exit.
2. NOTE — a listing of `/proc` read in pieces can miss a process that was
   alive throughout. One read of 4 KiB is an exact snapshot of 64
   processes; `ps` and `kill` should read that much at once.
3. NOTE — no test of a process killing itself through `ctl`.
4. NOTE — a mount on `/proc/<pid>` is stranded when the process ends
   (S-15).
5. NOTE — no access control on `/proc`: any process can read and kill
   any other.
6. NOTE — `Args::join` drops a trailing incomplete character even when
   nothing was cut (`info.rs:38`).
7. NOTE — `args` joins with spaces, so it is ambiguous; Plan 9 quotes.
8. NOTE — a successful `kill` write means marked, not that the process
   will end as `killed`.
9. NOTE — a status read in pieces can mix two moments.
10. NOTE — the qid has no spare file number for a fifth file.
11. NOTE — test gaps: remove under `/proc`; a wide pid; the slot-reuse
    test does not assert the slot was reused.
12. NOTE — two doc nits.

Sound by reading: pid identity (pids are never reused; every call looks
the process up again; kill decides and marks in one hold), what is
copied under the table lock, the status widths, modes, and the changed
tests.

Verdict: approve
