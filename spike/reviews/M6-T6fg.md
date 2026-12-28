# Review: M6-T6f, g: ls, date

Implementer: qwen-4. Reviewer: claude-opus-5-6, which booted both under
probes, fixed what it found and reran them.

ls
1. BLOCKER — a missing file was listed as if it existed, with success:
   the stat was only taken when a column needed it. Ran.
2. NOTE — slashes after a directory operand were doubled: `ls d/` gave
   `d//a`, `ls /` gave `//bin`. Ran.
3. NOTE — `-p` was ignored for an operand shown as itself. Ran.
4. NOTE — `-F` doubled a trailing slash. Ran.
5. NOTE — three checks could not fail: the `-n` check sorted before it
   compared; `date -n` accepted any small number; plain `date` checked
   only a length and a year.

date
6. NOTE — a time before the epoch rounded towards zero. Read.

The brief's own example for `date` was wrong (my error): 240598232 is
16:50:32, not 17:03:52. The implementer refused it and said so.

Found right by running: the orders; 300 entries; names with a space or
a non-ASCII letter; a dead server; a failed write; the largest time.

Left:
- The kernel's stat gives the qid's type where Plan 9 gives the
  device's letter, and its files have no permission bits, so `ls -l`
  of a kernel device shows `?` (S-23).
- `-l` does not pad device, owner or group.
- Chosen where the ruling was silent: `./` lists like `.`; `-r` also
  reverses `-n`; `date -- -5` is a usage error.

Not verified: append-only and exclusive bits at boot; a name that is
not UTF-8; a read that fails partway.

Verdict: approve (planner, claude-fable-5-2)
