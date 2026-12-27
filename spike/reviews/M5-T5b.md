# Review: M5-T5b, union directories, unmount and the bind commands

Implementer: claude-opus-5-6 (the qwen-4 run was stopped at 20 minutes
with 50 lines written). Reviewer: a separate claude-opus-5-6 agent,
read-only, working tree against 58788be. Nothing was built or run.

1. BLOCKER — `unmount "" /bin` removes everything mounted on `/bin`:
   absence and an empty name are the same call (`user/libr9/src/
   syscall.rs`, `port/src/syscall/file.rs:158`). Fix: absence is a null
   pointer; a non-null empty name is a bad path.
2. NOTE — the union snapshot and the bind of a union keep (device, qid)
   and drop the reference that keeps the file alive (`chan.rs:70, 118,
   266`; `namespace.rs:201-213, 269`). Safe for today's devices; wrong
   once a Chan carries a 9P fid. Fix: hold the members' Arcs.
3. NOTE — every Chan pays about 340 bytes for union state
   (`chan.rs:112-120`), moving it a size class up. Fix: one optional box
   made only for a union.
4. NOTE (T7) — "buffer too short" is recognised by its string; any other
   member error skips the member (`chan.rs:247-248`).
5. NOTE (T7) — a read at offset 0 shares the member's Chan with the
   sequential reads (`chan.rs:217-224`), which 9P directory reads do not
   allow.
6. NOTE (T6) — `Dev::close` runs on Chans that were never opened, and
   `Dev::open` cannot hand back a different Chan.
7. NOTE (T7) — the `reading` lock is held across a member's open and
   read; a silent server blocks every reader of a shared descriptor.
8. NOTE — a zero-length `pread` or `pwrite` returns 0 before the
   descriptor and mode are checked (`file.rs:266, 328`).
9. NOTE — the comments overstate `unmount` of a union `new`: one call
   removes one member.
10. NOTE — `fstat` of an open mount point gives the head's own name
    while `stat` gives the path's.
11. NOTE — no test of the flag parser beyond `-a` and `--`; none with
    two readers of one union Chan; the listing loops are unbounded.
12. NOTE — `eprintln!()` with no arguments does not compile.
13. NOTE — on several CPUs, `QLock::acquire` releases its lock before
    `sched()`, so another CPU could run the sleeper on a stack still in
    use. Predates the change.

Sound by reading: the cursor and member boundaries, where Chans are
dropped, bind's order and atomic room check, unmount's compaction, the
mode checks, S-12 and S-13.

Verdict: changes requested

## Round 2

Reviewer: a separate agent, read-only, working tree against 58788be.
`spike/gate.sh` was run and passes: fmt, dist and clippy on all three
architectures, `xtask test`, and the boot and reset checks on every
machine. Every finding the round was asked to fix is fixed, each with a
test that fails without the fix; findings 4-7 and 13 are carried, not
fixed — the ERR_SHORT string, the read-at-0 rewind, the reading hold
across a member's open, and the member-open helper in
`milestones/M5.md`'s "Carried to T7" list, close-on-unopened in the T6a
brief, and the QLock switch in S-14. I re-traced the union's locking and
lifetimes — the cursor under `union.reading`, the plain Chan's offset
under `state` serialized by `reading`, members cloned into the union and
dropped with its Chan outside any lock, no cycle between the table and a
union Chan, a Chan's kind fixed at construction — and the new init checks
for hangs and for passing for the wrong reason, and found nothing new to
raise.

1. Fixed (round-1 finding 1, the BLOCKER): absence is a null pointer and
   an empty non-null name a bad path (`port/src/syscall/file.rs:159-172`,
   with `walk_ns` at 41-49; `libr9::unmount` passes null for `None`,
   `user/libr9/src/syscall.rs:583-608`). The test covers null, empty and
   a bad pointer, and that a refused empty name takes nothing
   (`port/src/syscall/tests.rs:412-445`); init checks `unmount "" /bin`
   at boot.
2. Fixed (finding 2): members are `Arc<Chan>` clones
   (`port/src/namespace.rs:188-197, 202-214`), held by the union Chan
   for as long as it lives; what a bind or unmount displaces is dropped
   after the mounts lock (`namespace.rs:151-153, 181-183`).
   `the_members_close_with_the_union`
   (`port/src/syscall/tests.rs:330-353`) shows a member outliving an
   unmount of the table's copy and closing exactly once, with interrupts
   enabled — the five closes are the union's own, the two member Chans
   and the two the union opened.
3. Fixed (finding 3): `union: Option<Box<Union>>`
   (`port/src/chan.rs:175`), the box made only when a second member
   exists (`chan.rs:188-195`); the size test pins a plain Chan at one
   pointer of union state (`chan.rs:502-511`).
4. Carried to T7 (finding 4): in `M5.md`'s carry list. Not re-raised.
5. Carried to T7 (finding 5, with the member-open helper becoming a
   clone): same list. Not re-raised.
6. Carried to T6 (finding 6): the T6a brief in `M5.md` makes
   `Dev::close` run only for a Chan that was opened or created.
7. Carried to T7 (finding 7): same list; the hold across a member's
   open and read is at `chan.rs:117-132, 269-275`. Not re-raised.
8. Fixed (finding 8): `pread` checks the descriptor and the mode before
   the zero-length return (`port/src/syscall/file.rs:267-281`), `pwrite`
   the same (`file.rs:329-343`); the test fails a zero-length read or
   write of the wrong mode and of a descriptor that names no file
   (`port/src/syscall/tests.rs:358-389`).
9. Fixed (finding 9): the call's doc says one member per call and an
   empty non-null name a bad path (`file.rs:153-158`), the syscall
   header the same (`lib/syscalls.rs`, `UNMOUNT`), and the command's doc
   says a union takes a run per member
   (`user/unmount/src/main.rs:1-4`).
10. Fixed (finding 10): `stath` names the record with the path's last
    element through `dev::stat_as` (`file.rs:69-76`,
    `port/src/dev.rs:177-186`); `fstat` keeps the file's own name, and
    both say so (`file.rs:78-92`). Tested at
    `port/src/syscall/tests.rs:393-406`, including a buffer one byte
    short of the renamed record, and in init.
11. Fixed in substance (finding 11): two readers of one union Chan are
    tested on both sides. The kernel test cuts the second reader in
    while the first still holds the lock — it queues, is unwound, and
    takes its record up on the next read — and after the first released
    it — it reads at once — and asserts each record once either way
    (`port/src/chan.rs:518-593`). Init's two children read one `/bin`
    descriptor a record at a time, yielding between, and must see each
    of the eight records exactly once between them
    (`user/init/src/main.rs`, `check_two_readers_share_a_union`); the
    100-byte buffer holds one record of that union but never two, a
    record being 51 bytes plus the name, and the readers cannot hang:
    the sleeping lock serializes them, each read makes progress, and
    EOF ends each. The listing loop is bounded
    (`port/src/syscall/tests.rs:230-247`). The flag parser still has no
    unit tests — `user/` has no test harness at all — but every branch
    of it is now exercised through the commands' usage checks (grouped
    `-bc`, `--`, unknown `-ax`, clashing `-ab`, wrong operand counts),
    verified at boot; a parser test harness belongs to a later
    milestone, not this one.
12. Fixed (finding 12): `println!` and `eprintln!` have no-argument
    arms (`user/libr9/src/lib.rs:162-181`); the tree builds warning-free
    at the gate, and `user/echo` uses the arm.
13. Carried as S-14 (finding 13): `spike/issues/S-14.md`, milestone M9.
    Not re-raised.

No new findings. The union read loses no record on a short buffer (the
error leaves `reading.next` where it was, `chan.rs:126-128, 269-274`),
the member skips and the first-error walk are as round 1 found them,
bind's room check stays atomic (`namespace.rs:122-131`), and the new
code follows the code rules: fixed arrays where the size is known, doc
comments only, no inline comments.

Verdict: approve

## Round 3

Planner: fix round by the implementing agent; gate ok, virt 40/40 and
raspi4b 20/20 after it. Findings 4, 5 and 7 are in the T7 carry list,
6 is in the T6a brief, 13 is S-14. S-11, S-12 and S-13 are done. Three
behaviours rest on two agents' memory of Plan 9, not on its source: a
member that fails to open is skipped, `MCREATE` stays with the first
member of a bound union, and `unmount` removes the first matching
member.

Verdict: approve (planner, claude-fable-5-2)
