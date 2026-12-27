# Review: M5-T7b, devices that keep state per Chan

Implementer: claude-opus-5-6. Reviewer: a separate claude-opus-5-6
agent, read-only; nothing built or run; Plan 9 comparisons from memory.
No path found that leaks a state, gives it back twice, or calls a
device under an interrupt-masking lock. No blocker.

1. NOTE — `namespace::create` treats every lookup error, ERR_NOMEM
   included, as "file is missing" and creates (namespace.rs:314).
2. NOTE — device errors are `&'static str`: a server's Rerror text
   cannot be returned, and the kernel decides by an error's text
   (ERR_NOMEM, ERR_SHORT), which a server's own text could match.
3. NOTE — a release or close that waits for a reply can hang a process
   for good: a server exiting with a file open on its own tree; `kill`
   does not help. The order in `close_files` is load-bearing and
   undocumented; a release may run with no descriptor, name-space or
   environment group.
4. NOTE — `pread` at offset 0 on a directory leaves the Chan's own
   offset where it was; a strict 9P server then refuses the next
   sequential read, and a union swallows the refusal.
5. NOTE — a gone Chan can still be walked, cloned, read and written.
6. NOTE — `open_members` fails on ERR_NOMEM from `again` but drops it
   from `dev::open`.
7. NOTE — `env_qid`, `fd_qid`, `proc_qid`, `srv_qid` are dead; `dev_qid`
   is test-only.
8. NOTE — test gaps: an open that returns another Chan with a counted
   state; close-on-exec, dup onto an open descriptor, a failed rfork;
   one test makes no counted state; the counting write does not check.
9. NOTE — a long doc line; `set_private` must not replace a state the
   device wants back; `impl Into<Node>` lets a stateful device pass a
   bare qid.

Verdict: approve

## Round 2: planner

The implementer's agent fixed notes 1 and 3 to 9 (note 2 is decision
20, done by the mount device). Shown failing with their code broken:
the create check, the rewind (plain, union cursor, union offset), the
second remove, a member's open without memory, dup and close-on-exec,
a failed rfork, an open of an open file. A `debug_assert!` that
interrupts are unmasked when a device gets a Chan back stayed clean in
the gate and stress boots, and found two faults in host test code.

Checks: gate ok; virt 40/40, raspi4b 20/20 after the fixes. The first
round's one raspi4b failure was the timer self-test (S-9), before any
process exists.

Left for the mount device's subtask:
- A directory read at an explicit non-zero offset does not advance the
  Chan's own offset; it should, as a read at 0 now does.
- A server holding a file on its own tree in a lower descriptor than
  its connection can hang at exit; the mount device clunks without
  waiting.
- A release reached with no name-space or environment group would
  panic in `current_ns()`/`current_env()`; no built-in device does.

Behaviour change: `pread` at offset 0 on a directory rewinds it.

Not verified: a device that really sleeps in release or close.

Verdict: approve (planner, claude-fable-5-2)

