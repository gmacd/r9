# Review: M5-T6b, the fd and srv devices

Implementer: claude-opus-5-6. Reviewer: a separate claude-opus-5-6
agent, read-only. Nothing was built or run; statements about Plan 9 are
from memory. No blocker.

1. NOTE — the test for a write to a removed srv file fails at the
   descriptor lookup and never reaches the removed-entry case
   (`devsrv.rs:334`).
2. NOTE — nothing at boot reads `/srv` or `/fd` as a directory, and the
   srv read copies the 32-entry table (about 1.5 KiB) out of the hold on
   a 16 KiB stack.
3. NOTE — a directory read can miss a live entry when an earlier one
   goes between reads. Records stay whole. The env device is the same.
4. NOTE — `OTRUNC` on a srv file is checked before the lookup, so a name
   that has gone reports `file already exists`.
5. NOTE — the srv table is global, 32 entries, with no owner: anyone can
   fill it or remove any entry, and entries outlive their creators.
6. NOTE — S-15 also covers `/srv`.
7. NOTE — host test gaps: qid distinctness, piecewise directory reads,
   `/fd/n` on a directory or on `/fd`, `OCEXEC` through `/fd/n`, a srv
   write at an offset.
8. NOTE — names are not checked for control characters, so a name with a
   newline splits an `nctl` line.
9. NOTE — one over-long comment line.

The implementer's choices are accepted: no per-Chan state; `OEXEC` and
`ORCLOSE` refused on `/fd/n` and `/srv/name`; a srv file cannot be
posted; create of an existing srv name fails; srv files are created
`OWRITE`; an open before a post fails; whitespace around the number.
`echo` writes the number and the newline separately, so the second write
to a srv file fails: `echo` should write once.

For T7: an open of a posted pipe gives the same `Arc<Chan>` each time,
so Arc identity can find an existing 9P session; once a Chan is a
mounted connection, ordinary reads and writes on it must be refused in
`pread` and `pwrite`.

Verdict: approve

## Round 2

Planner: the implementing agent fixed notes 1, 2, 3, 4, 7, 8 and 9 and
made `echo` write once; gate ok. Note 5 is S-16 and note 6 is in S-15.
It also fixed a host test that took a QLock with no current process and
so depended on test order: 2 failures in 1500 runs of the suite before
this branch, 142 in 1500 on it, none after. No second review: the first
approved and the round changed tests, one check's position and `echo`.

Verdict: approve (planner, claude-fable-5-2)
