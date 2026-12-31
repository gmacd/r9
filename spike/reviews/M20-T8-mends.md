# Review of the mends of M20-T8

**Verdict**: can be merged at 3be5cfb5, after one small mend in `has_open` (finding 1). fca02439, 3a210997 and 2d7310fe must not be taken alone: the first two don't build for the machine, and the selftest fails on 2d7310fe.

**What I ran**: my cases ran on fca02439 plus the selftest line of 3a210997 and your `Vec` line, which has the same code as 2d7310fe. The selftest ran on 2d7310fe, and on 2d7310fe with your then uncommitted diff. That diff is byte for byte 3be5cfb5.

## Your findings 2 and 3 again (tried, aarch64 in QEMU)
- **Finding 2 is mended.** In three windows, `sleep` ran as `none`, `ann` and `r9`. `delete` of the windows ended all three.
- **Finding 3 is mended for the plain case.** `none` in a window wrote `notegroup <pid of r9's sleep>` and then `delete`. The sleep went on.
- Not run again: `halt` with a program of `none` in a window. The old wait of 10 s should be gone for the same reason.

## Findings, worst first

**1. `lib/winfs/src/server.rs:205`, `has_open`: a process that doesn't use the window can still be hit. Tried, two ways.**
- **a. The current directory counts as an open file.**
  - The first line of `/proc/N/fd` is the directory alone, and `has_open` reads it like the others.
  - The victim's directory was `/tmp/a b M 1 (38 0/cons`, and all its descriptors were `/dev/null`. `none` named it from window 3 and deleted the window. The victim, r9's `sleep 6666`, ended.
  - The victim must `cd` there, so it is narrow.
  - Mend: skip the first line.
- **b. A file of another server with the same number and name counts.**
  - `/tmp/q/snarf` in a `ramfs` had qid path 2b, which is `snarf` of window 2. r9's `sleep 7777 </tmp/q/snarf` was named by `none` from window 2, and ended.
  - `ramfs` numbers its files in order, so such a file is easy to make. The victim must open it.
  - Read, not tried: a file left open from an earlier `wsys` with the same window number matches too.
  - Mend: give the qids of `winfs` a version that is chosen at each start of `wsys`, and compare it. The `fd` line shows it. Until then, say in decision 102 that the look compares only number and name.
- A test for each belongs in `a_process_uses_the_window_whose_files_it_has_open`.
- A newline in a name can't forge a line: the kernel refuses control characters in paths (read).

**2. By `/mnt`, `none` can still end what uses another window (read).** A program that inherited a mount of all windows can write any `consctl` and `wctl`. So it can name any process that has a file of that window open, such as a background job of the owner's shell, which ^C normally doesn't reach. This is the hole that decision 102 leaves to T9. The decision speaks only of deleting a window; it should name the notes too.

**3. `spike/reference/users.md:333`: the last sentence is wrong where it stands.** "So one user can't take the windows ... of another" follows directly on "A program that became another user in a window keeps the mount, and with it what the owner can do there". Mend: put it before that sentence, or write "Without such a mount, one user can't ...".

**4. `user/archive/lib/man/4/ramfs:37`: a sentence in the wrong place.** "Each user leads the group of their own name" stands after the paragraph on mounts. It belongs with the group and mode above. It is true.

## Which programs lose their notes
- **All of 0 to 2 redirected, no window file open:** loses them. Tried: `window sleep 5001 </dev/zero >/tmp/o >[2]/tmp/e` outlived its window. wsys(4) and decision 102 say so.
- **A window file reached by a bound name with another last part:** loses them. Tried: after `bind /dev/cons /tmp/con`, a sleep with only `/tmp/con` open outlived its window. No page says it. It is rare; a version in the qid (finding 1b) would let the name check go, and mend this too.
- **`window rc -c '...'` whose child has all redirected:** keeps them. Tried: shell and child ended with the window.
- **`menu`, `init`'s halt window, `acme`:** keep them (read). `menu` holds `wctl`, `init` holds `consctl` and `cons`, and `acme` holds `consctl`.
- **An interactive shell whose child uses the window:** keeps them (read). The shell is the named process and has `cons` open.
- **doom:** not checked.

## The selftest case, `check_note_groups`
- **It can fail.** It did so twice in my runs, both by faults of the test:
  - On 2d7310fe: "files, name space, environment or memory are shared". `RFENVG` was missing.
  - With only `RFENVG` added: "a window's note doesn't reach another user's program". By reading, the child had inherited selftest's note handler, which ignores a hangup.
- 3be5cfb5 mends both. `boot-check virt-selftest: ok`, one run.
- By reading, it also fails without the filter, and with the old filter by owner.
- **It can fail without a fault on a slow machine (read).** Each process sleeps 20 s from its own start. If the whole sequence takes `first` longer than that, it ends with "no note came". Mend: a much longer sleep, as the test ends the processes itself.
- **It can pass with a fault, narrowly (read).** `is_running(first)` is asked once, right after `last` ended. A wrong note still on its way to `first` would be missed, and the later `ends(first, ...)` would accept it.

## Texts
- wsys(4), window(1), bind(1) and ramfs(4) are true, but for the place in finding 4.
- Decision 102 is true but for what finding 1 shows: "the process must have a file of the window open" is not quite what is checked.

## Not checked
- `spike/desktop-check.sh` on the new head. Its `chmod +x` was only read.
- The host tests, clippy, x86-64 and riscv64, `raspi4b`, and the other machines of boot-check.
- The parts of the diff in `diskfs`, `rc` and `port`, beyond the message of `rc`.
- `uses` reads `/proc/N/fd` in pieces of 512 bytes. A line could be spliced if descriptors change in between. Read, not tried.

Cases, outputs and scripts are in `/home/dev/code/r9/m20-t8/target/scratch/review/mends/`: `out-1.txt` and `out-cases-2.txt` to `out-cases-4.txt` for the cases, `out-selftest-head.txt`, `out-selftest-env.txt` and `out-selftest.txt` for the three selftest runs. My worktree is removed, and no process of mine is left. Nothing was committed or pushed.

## What was done (by the author)

- 1: the first line isn't looked at, and the name doesn't count any more. A number of the server's own, chosen at its start, was tried first. A server of somebody else's can copy it, which a check of the selftest showed. So the kernel numbers the connections, and `/proc/N/fd` has that number: see M20-T8-connections.md.
- 2, 3, 4: the texts are mended.
- The selftest's programs sleep 100 times as long, and the look at the first one comes a moment later.
