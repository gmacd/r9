# Review: M5-T6a, open Chans, create and remove, the env device

Implementer: claude-opus-5-6. Reviewer: a separate claude-opus-5-6
agent, read-only, working tree against 577f83e. Nothing was built or
run; statements about Plan 9 are from memory.

1. BLOCKER — a user program can fill the 4 MiB kernel heap through
   `/env` (64 variables of 8 KiB per group, a group per `RFCENVG` child),
   and the next walk panics in the infallible `Arc::new` of a Chan
   (`chan.rs:221, 236`). `Env::create` itself makes the variable and then
   allocates its Chan infallibly. Fix: Chan constructors return a
   `Result`; `Env::create` leaves nothing behind on failure.
2. BLOCKER — an open union directory does not stay in the environment
   group it was opened in: members open lazily under whichever process
   reads first (`chan.rs:150-160`). Fix: open the members when the union
   is opened.
3. NOTE — an open that returns an already-open Chan drops the caller's
   `OCEXEC`, and nothing checks the access mode asked for against the
   Chan's (`chan.rs:395-399`, `dev.rs:217-221`). The fd and srv devices
   need this settled.
4. NOTE — `RFNAMEG` is `1 << 9` and its doc says the number is Plan 9's,
   which is `1 << 0`. The other flags match.
5. NOTE — `remove` of a mount point leaves a mount that can never be
   unmounted, since its place is gone. Plan 9 refuses.
6. NOTE — `create` can fail spuriously against a concurrent `remove`;
   the doc implies the retry covers it.
7. NOTE — the environment group is a named field in every Chan's state;
   each coming device needs its own. Fix: one device-private slot.
8. NOTE — an unbounded loop in `running_out_of_memory_changes_nothing`;
   `with_allocations` does not restore its limit on panic; the `RFENVG`
   and `RFCENVG` failure paths, and `ORCLOSE` with `OCEXEC` across exec
   or at death, are untested.
9. NOTE — a full group reports "out of memory"; `putenv` of a value over
   8 KiB destroys the old value first.

The implementer's departures are accepted: the running process's group,
fixed at open; qid paths unique across groups; a table that grows to 64,
as Plan 9's devenv grows its own; a sleeping lock on the table;
`RFCNAMEG` moved to Plan 9's number; directories open `OREAD` only; a
create with no free descriptor leaves the file.

For T7: walk, attach, `again`, `child` and `open_member` become fid
clone and walk; a walked Chan needs a release operation; `Dev::remove`
must mark the fid gone; `Dev::create` must clone the directory first.

Verdict: changes requested

## Round 2

Reviewer: a separate read-only agent, the same working tree against
577f83e. `spike/gate.sh` was run and passed (exit 0: dist and clippy
for all three architectures, `cargo xtask test`, boot-check,
reset-check); the stress tests were not run.

All nine round-1 findings are fixed correctly and completely, with the
verdicts below. The designated areas were examined: the fallible Chan
constructors and every caller of them; panic-capable allocations
reachable from a syscall — none remain, each architecture's
`alloc_error_handler` panics "oom" into `wait_for_reset`, so the
`Arc::try_new`/`Box::try_new`/`try_reserve` discipline is what keeps
the machine up and it holds on every syscall-reachable non-test path
(the process runq is fixed-capacity); union member opens;
close-on-exec as a per-slot bit; `namespace::remove`; `chan::Private`;
and the new init checks, which cannot hang and cannot pass for the
wrong reason — `check_remove_on_close`'s parent awaiting the child
implies the ORCLOSE removal has run, by exit.rs's ordering, and
`check_create_through_a_bind` covers the `bind -a` refusal and the
`bind -ac` success alike. rfork is sound: every group is built before
the table lock and dropped after it on failure (fork.rs:146-247), the
flag validation is sound (process.rs:41-48), and the qlock lock order
is documented and held. Two new NOTEs remain; neither blocks.

1. Fixed. The constructors return a `Result` through
   `Arc::try_new`/`Box::try_new` (chan.rs:207-239), and `Env::create`
   makes the Chan before the variable, so a failed `make` leaves
   nothing behind (devenv.rs:251-262, the ordering documented at
   248-250). The qid path a later failure burns is benign: paths are
   never reused, an accepted round-1 departure.
2. Fixed. `open_members` opens each member when the union is opened,
   passing one that does not open over (chan.rs:402-412), called from
   `dev::open` after `set_open` (dev.rs:218-224), and the members keep
   the opening process's group through `Private::Env`
   (devenv.rs:231-246). A failure part way through `open_members` is
   clean: the union Chan is open `OREAD` with no ORCLOSE, and the
   members opened before it drop with no-op closes.
3. Fixed. `close_on_exec` is a per-slot bit (fd.rs:25) taken at alloc
   (fd.rs:99-107) and cleared only after the image loads
   (syscall/exec.rs:56-68); dup and the pipes never mark it (fd.rs:32,
   113-123, 176). Tested at fd.rs:317-332 and syscall/tests.rs:584-594.
4. Fixed. `RFNAMEG` is `1 << 0` (lib/syscalls.rs:201).
5. Fixed, with one path left open: finding 10 below. `remove` refuses
   a mount point with `ERR_MOUNTPOINT` (namespace.rs:334-340, the
   string at 40) and the doc now states the remaining race gap
   (namespace.rs:330-333).
6. Fixed. `create` retries against a file made since the walk failed
   (namespace.rs:323-327), and the doc now states that the other
   direction has no second try (namespace.rs:300-307).
7. Fixed. One device-private slot: `Private` is `None`, `Word` and
   `Env` (chan.rs:88-98), set by the env device (devenv.rs:244, 260).
   `Word` is unused; it stays because T7's srv and fid devices will
   want a word of their own, and PROCESS.md names no rule against a
   dormant variant — not a finding.
8. Fixed. `with_allocations` restores its limit through a `Restore`
   guard that drops on panic too (testalloc.rs:36-47); the loops are
   bounded over fixed tables (proc/tests.rs:686-705, devenv.rs:594-612,
   namespace.rs:988); the `RFENVG` and `RFCENVG` failure paths are
   covered at every allocation count below the need
   (proc/tests.rs:686-705); a pipe without memory gives its slot back
   (devpipe.rs:698); and `ORCLOSE` with `OCEXEC` across exec and at
   death is covered by init's `check_remove_on_close`
   (user/init/src/main.rs:1599-1626), the kernel test
   (syscall/tests.rs:587-594) and proc/tests.rs:709-728.
9. Fixed. A full group reports `ERR_FULL` (devenv.rs:37, 178-180,
   tested at 463), and `putenv` refuses a value over `ENV_VALUE_MAX`
   before it creates or writes, so the old value survives
   (user/libr9/src/env.rs:20-27).

New findings:

10. NOTE — `ORCLOSE` on a self-bound file strands its mount slot for
    good. `bind(v, v, MREPL)` is legal — the only check is that file
    and directory match (namespace.rs:118-120) — and the mount holds
    the place and a member `Arc` (namespace.rs:140-149). Opening
    `/env/v` with `ORCLOSE` crosses to a fresh Chan of the same place
    (namespace.rs:294-296 through chan.rs:207-217 and 229) while the
    mount keeps its own reference; when the opener ends, that Chan's
    drop runs `Env::close` and removes the variable by qid path
    (devenv.rs:264-269, 292-302) — a device-level remove that never
    passes `namespace::remove`'s mount-point guard. The slot now names
    a place that can never resolve again, qid paths being a monotonic
    counter (devenv.rs:49-53): neither `unmount`, which walks `old`
    (syscall/file.rs:198-201), nor `bind`'s slot search
    (namespace.rs:131-135) can reach it, and each cycle leaks one of
    the `NMOUNT` = 32 slots (namespace.rs:27) until bind fails
    `ERR_NOMEM`. Since init forks children that share its group
    (user/init/src/main.rs:139 and the others pass `RFPROC` alone), a
    user program can exhaust the whole tree's mounts. This is exactly
    the state finding 5's fix refuses, and the documented gap "a bind
    that comes after that check is not held off" (namespace.rs:332-333)
    does not cover it — no race is needed. A true union cannot reach
    it: `MBEFORE` and `MAFTER` need directories (namespace.rs:122-127)
    and a union directory opens strict `OREAD` only (dev.rs:343-345),
    so a self-bound file is the only configuration. Fix: refuse
    self-binds in `namespace::bind` — `new.place()` equal to
    `old.place()` returns `ERR_BADARG` beside the is_dir check
    (namespace.rs:118-120) — plus a regression test that a cycle of
    create, self-bind, `ORCLOSE` open and death leaves the slot free.
11. NOTE — `rfork` accepts `RFFDG` and `RFCFDG` together
    (syscall/process.rs:41-48, asserted at syscall/tests.rs:19), while
    M5.md:421-424 says the copy and the fresh start of a group together
    "are an error, as `RFFDG` with `RFCFDG` is". This predates the
    diff — HEAD accepts the pair and T5b approved it — but this change
    extends the both-check to the environment pair
    (syscall/process.rs:43-47) while leaving the fd pair, so the
    divergence from the brief now sits in touched code. Either the
    brief or the implementation should give way; which one is the
    milestone owner's call, not a fix to make unilaterally here
    (PROCESS.md: no workarounds).

Verdict: approve

## Round 3

Planner: fix round by the implementing agent; gate ok, virt 40/40 and
raspi4b 20/20 after it. Finding 10 is S-15: the self-bind is one of
several ways to remove a mounted place, so refusing it alone would not
close the hole. Finding 11: `rfork` now refuses `RFFDG` with `RFCFDG`,
as Plan 9 does; I made that change. S-8 is done. The growable
environment table is accepted on two agents' memory of Plan 9's devenv.

Verdict: approve (planner, claude-fable-5-2)
