# Review: M6-T6a, wc

Implementer: qwen-4. Reviewer: claude-opus-5-6, which ran the decoder
and the counting loop on the host against Rust's own UTF-8 decoding
over 2,902,793 inputs with random block boundaries: no difference. The
output format, errors and the init check were read, not run.

1. NOTE — the usage text has the reference's spaces in one bracket and
   not the other; other programs use `[-abc] [file ...]`.
2. NOTE — the rune rule, copied from the ruling, can be read as
   something the code does not do.
3. NOTE — the init check never uses `-r` or `-b`: the decoder is
   untested in the tree, and swapped columns would pass.
4. NOTE — operands collected into a `Vec` only to count them.
5. NOTE — doc comments are long and say the same thing in four places.
6. NOTE — `init`'s commands file is not ready for a second command:
   helpers copied from the ramfs checks, a 50-line runner with `wc`
   fixed in it.
7. NOTE — the missing-file message is not in the expected boot output.
8. NOTE — a file without a final newline.

Verdict: approve, notes to fix before more commands copy it

## Round 2

A second claude-opus-5-6 agent fixed notes 1 to 8, reviewed `mkdir`
(qwen-4) and fixed what it found there:

- `mkdir -p a//c/d//` made the directory and then failed, because the
  text before the last slash was taken as a parent. Seen by booting the
  old program under the new check.
- `-m +7` was accepted; bits above 0777 went into the create call.
- The check of a bad `-m` passed whatever the parser did.

init's checks now go through one runner that captures output,
diagnostics and status.

Left: `mkdir` stats before it creates, because create empties a file
that exists; a file made between the two would be emptied. There is no
exclusive create. Filed as S-22.

Not verified: the old `mkdir` on the `-m` inputs (read, not run);
relative and device paths.

Verdict: approve (planner, claude-fable-5-2)
