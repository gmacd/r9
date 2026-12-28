# Review: M6-T6c, d, e: rm, cp, mv

Implementer: qwen-4, one command to a run. Reviewer: claude-opus-5-6,
which booted the programs under probes, then fixed what it found and
reran the probes.

rm
1. BLOCKER — `-r` stopped at the first entry it could not remove,
   blamed the operand and left the siblings. Ran.
2. BLOCKER — `-r` on a deep tree failed with `bad file descriptor`:
   each directory stayed open during the walk. Ran, 116 levels.
3. NOTE — an entry whose path is too long blamed the operand.

cp
4. BLOCKER — faults at the target were blamed on the source: `cp g
   no/h` said `g: file does not exist`. Ran.
5. NOTE — a directory of the file's name in the target directory gave
   `bad argument`.
6. NOTE — the error from closing the target was dropped. Read.

mv
7. BLOCKER — `mv . u` and `mv w/. w/q` moved the directory up a level:
   parents were compared on uncleaned paths. Ran.
8. BLOCKER — the target was created before the source was opened, so
   an unreadable source destroyed the target. Read.
9. BLOCKER — the source was removed before the target was closed.
   Read.
10. NOTE — across directories onto an existing file kept the old
    file's mode. Ran.
11. NOTE — when the rename failed after the target was removed,
    nothing said so. Ran.

Found right by running: a truncated path can never name another file
(join fails, it does not cut); onto-itself in every spelling, before
anything is emptied; `-f`; a failed copy across directories removes
the partial target and keeps the source (with `ramfs -m 1`).

All fixed by the reviewer; cp and mv now share `libr9::copy`.

Left:
- `mv` onto an existing file loses that file if the rename or the copy
  then fails; it says so. An atomic replace needs the server's help.
- Two sources with the same last name moved into one directory keep
  only the second.
- Copying a device gives a file of mode 0.
- `init` could not fork after its heap grew by a few megabytes (S-20).

Not verified: a read error partway through a file; a failing close; a
source that can be stat'ed but not opened; union directories.

Verdict: approve (planner, claude-fable-5-2)
