# Review: M5-T5a, name-space groups and bind

Reviewer: claude-opus-5-6, read-only, working tree against 8f355b1.
Nothing was built or run. `ns` is `port/src/namespace.rs`, `root` is
`port/src/devroot.rs`, `file` is `port/src/syscall/file.rs`.

1. BLOCKER — crossing the last element returns the mount table's own Chan
   (`ns:289-291`), so every opener shares one offset: a second open of
   `/dev` reads end of file at once. Fix: a new Chan from the head's
   device and qid; a member Arc never leaves `lookup`.
2. BLOCKER — a crossed Chan keeps the member's old name (`ns:289-291`,
   test at `ns:543`), so `chdir /bin` then `open cons` cleans to
   `/boot/bin/cons`, and `fd2path` gives the old name. Fix with 1: name
   it with the path walked.
3. BLOCKER — the root device still identifies files by Chan name
   (`root:77-86, 88-131, 153-160`). A bind of a boot directory works one
   level deep; a bind onto a place under `/boot` reads the wrong file or
   none; every empty root directory contains the root's children. Fix:
   serve by qid alone; delete `boot_rel` and the by-name paths.
4. BLOCKER — `MBEFORE|MAFTER` is accepted and acts as `MBEFORE`
   (`ns:109`). Fix: refuse it.
5. BLOCKER — `#` names are not cleaned and the device spec is confused
   with the first element (`file:55-56`, `ns:238-249`): `chdir("#c")`
   breaks every relative path, `#c/../x` sends `..` to the device,
   `#ccons` opens the console, and `attach` gets the whole path. Fix:
   split at the first `/`, pass only the spec to `attach`, clean the
   rest, and let `clean` treat a `#x<spec>` prefix as a root.
6. BLOCKER — flags are stored per mount point, not per member
   (`ns:39-45`), so a later bind loses an earlier member's `MCREATE`.
7. NOTE — mount-point identity compares the qid version (`ns:118, 184`);
   it must compare device, path and type only.
8. NOTE — the fallback to a boot name space for a process with no group
   (`file:65-68`) hides a broken invariant and allocates per call.
9. NOTE — what comes next needs: a Chan's reference to the union it was
   crossed through (union reads); `Dev::walk` and `attach` returning the
   new Chan's private state, and a device clone (9P fids); a device
   instance number in Chan and the mount key (two mounted servers).
   `bind`'s `new` takes only the head of a union; Plan 9 copies all of
   its members.
10. NOTE — no harmful drop or deadlock found. `rfork` allocates and
    copies the table with interrupts masked under the process table lock.
11. NOTE — `#` names cross mounts; Plan 9's do not.
12. NOTE — init's `MAFTER` check passes if `MAFTER` does nothing; the
    displaced-member test would pass with the drop inside the lock; the
    full-table tests do not check the table is unchanged. Missing tests
    listed for findings 1 to 5.
13. NOTE — the implementer's two deviations are sound: init cannot fill
    the table, and the boot heap assertion covers leaks.
14. NOTE — two doc errors in `user/init/src/main.rs` (1368, 1494).
15. NOTE — on several CPUs every path call takes the process table lock
    and then the group lock per element.

Outside the change: nothing seems to store the open mode in a Chan after
`Chan::new`, so `close_flagged(OCEXEC)` may never match. Not followed up.

Verdict: changes requested

## Round 2

Reviewer: Qwen4 35B-A3B, a fresh reviewer, read-only, working tree
against 8f355b1.  `spike/gate.sh` was run: **gate: ok** — fmt, build
and clippy on aarch64, x86_64 and riscv64, `xtask test`, the QEMU boot
checks on all three boards, and the reset check.  Every finding below
was verified by reading code; no source file was changed.  `ns` is
`port/src/namespace.rs`, `root` is `port/src/devroot.rs`, as in
round 1.

Round 1's findings, same numbers:

1. Fixed — `lookup` returns a new Chan from the head's device and qid,
   named with the path it walked (`ns:208-213`); a member's `Arc` never
   leaves `lookup` — `union_on` copies the `Arc`s out under the lock and
   walks with it released (`ns:13-17, 149-158`).  Tests:
   `the_last_chan_crosses_only_when_asked` (`ns:496`) and
   `opens_of_a_mount_point_have_their_own_offsets`
   (`port/src/syscall/tests.rs:193`).
2. Fixed — the same line names the crossed Chan with `chan.name()`, the
   path walked, not the member's.  init asserts `fd2path` of a file
   opened under a bind gives the bind's name
   (`user/init/src/main.rs:1488-1491`).
3. Fixed — the root serves by qid alone: `place` (`root:75-94`) and
   walk, stat, open and read all go through it; the by-name paths are
   gone.  The qids are injective and bounded: files are `16 + index`
   with type 0, directories `0x8000_0000 + index * SPAN + cut` with
   `cut < SPAN`, each directory's qid given once, by its first entry
   below (`root:168-184`); the root's own directories are 0–9 and
   `/boot` (dir 2) matches before `ROOT_CHILDREN` (`root:86-91`); every
   other qid fails through `bootfs::entry`'s bounds check
   (`root:76, 83-85`), so a stale or crafted qid gives `ERR_NOENT`,
   never an out-of-bounds read.  Tests: `a_bind_moves_the_boot_files`
   and `the_boot_archive_serves_under_boot` (`root:318, 358`).
4. Fixed — `MBEFORE | MAFTER` is refused (`ns:107-113`), test
   `before_and_after_do_not_mix` (`ns:354`); init also asserts the
   refusal at runtime (`user/init/src/main.rs:1540-1542`).
5. Fixed — `clean` treats a `#x<spec>` prefix as the root
   (`port/src/path.rs:33-39`, test `a_device_name_is_a_root`
   `path.rs:150`), and `lookup` splits at the first `/`
   (`ns:191-200`), passing only the spec to `attach`, so `#ccons` now
   fails: the console refuses a non-empty spec with `ERR_BADSPEC`
   (`port/src/cons.rs:85-87`).  `..` stops at the device: init checks
   `chdir("#c")` then `../null` (`user/init/src/main.rs:1417-1420`).
6. Fixed — flags live per member: `Member { chan, flags }` (`ns:33-36`),
   stored by each bind (`ns:140`) and copied per member by `rfork`
   (`ns:82-87`); test `a_member_keeps_its_own_flags` (`ns:366`) checks
   the copy too.
7. Fixed — `is_on` compares the device, the qid path and the qid type
   only (`ns:53-56`), test `a_place_is_its_device_path_and_type`
   (`ns:386`).
8. Fixed — the fallback is gone; `current_ns` panics when the process
   has no group (`port/src/proc/mod.rs:490-497`).  The panic is out of
   reach of a user process: every user process takes one at start
   (`port/src/proc/fork.rs:116`) and `rfork` always sets `proc.ns`
   (`fork.rs:168-174, 214`); `close_files` takes the group out before
   `die` (`port/src/proc/exit.rs:28-34`) and a dying process runs no
   more calls; kernel processes make no calls.  Test
   `a_process_needs_a_name_space` (`port/src/proc/tests.rs:620`).
9. Open, deferred — union reads, fids, device instances, and `new`
   taking the whole of a union: future work, none of it blocks this
   milestone.  Accepted.
10. Verified — `rfork` builds the child's group before the table lock
    (`fork.rs:168-174`) and drops it after the hold when there is no
    child (`fork.rs:221-228`); test
    `a_failed_rfork_drops_its_name_space_after_the_hold`
    (`proc/tests.rs:577`).  `FdGroup::copy` still allocates under the
    lock (`fork.rs:203-209`) — pre-existing, outside this change.
11. Fixed — a `#` name carries `mounts: None` and crosses no mount
    (`ns:194-198, 209`), test `a_hash_name_crosses_no_mount` (`ns:572`).
12. Fixed — `a_displaced_member_closes_after_the_hold` asserts the
    masked-close count is unchanged by the bind (`ns:451-466`);
    `the_table_fills_and_the_bind_fails` (`ns:316`) and
    `the_union_fills_and_the_bind_fails` (`ns:337`) assert every mount
    and the whole union are unchanged after `ERR_NOMEM`; the tests
    findings 1–5 asked for are in (`ns:496`,
    `syscall/tests.rs:193`).
13. Acknowledged — the two deviations remain sound; nothing to change.
14. Fixed — both docs are now accurate: the `echo_lines` doc's `^D` and
    end-of-file wording matches the console's read
    (`user/init/src/main.rs:1368-1370`, `cons.rs:222-229`), and the
    `MBEFORE` union doc (`user/init/src/main.rs:1497-1499`) matches
    `bind`'s order.
15. Open, deferred — the per-element table-then-group lock cost on
    several CPUs: future work.  Accepted.

Outside the change: resolved — `dev::open` keeps the full mode on the
Chan and shows the device `mode & !OCEXEC` (`port/src/dev.rs:178-182`),
so `close_flagged(OCEXEC)` matches what was opened with it.

One new observation, no action needed: `boot_children` leaves out an
entry whose name is not text (`root:171-183`, `text(rest).ok()?`), so
such a boot file could be listed, walked or stat-ed nowhere.  The
behaviour is documented at `root:166-167` and only a hand-crafted image
could reach it — the kernel embeds its own archive — so it stands as
is.

Verdict: approve

## Round 3

Planner: fix round by claude-opus-5-6, with fourteen fixes each shown
failing a named test with the fix removed; gate ok, virt 40/40, raspi4b
20/20. The close-on-exec observation was a real bug and is fixed in
`dev::open`. Left open: S-11 (mode not enforced), S-12 (walk through a
console file), S-13 (stat name under a bind). Finding 9's list is carried
into the T5b and T7 briefs. Decision 18 records that `#` names cross no
mount.

Verdict: approve (planner, claude-fable-5-2)
