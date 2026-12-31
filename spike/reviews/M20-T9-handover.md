# Review of the hand-over of a disk (M20-T9)

**Verdict**: not yet. Mend findings 1 to 3 first; 1 and 3 are small in code. I found no way in which a user's file or its text is lost. But a disk prepared by its raw bytes ends with an error and `eve`'s list trusted. And "no `/adm` means not done" isn't true for a disk that had an `/adm`.

"Tried" is a host test of mine against the real `Fs`, or the real `xtask` on an image that I made.

## Findings, worst first

**1. Two entries `adm` in the root: the run fails, and leaves the second one trusted.** `lib/diskfs/src/fs/handover.rs:103-120`; `check.rs`, `check` ("does not look for two files with one name"). Tried.
- The root had two directories called `adm`. Both were `adm`'s, 755 and 644, with a list by which `eve` leads `r9`. No file operation makes that, but whoever can write the bytes of the disk can.
- `check` finds nothing wrong. The first `adm` goes to `/adm.old`. All files become the user's and are closed. The last rename then fails with "file already exists".
- Before the run the list was refused, because the root was open. After it the root is `r9`'s and closed, so the second `adm`'s list **counts, and nothing is said**. `eve` leads `r9`.
- `/adm` is there, so the disk also passes for done. Its `/adm/owner` says `eve nologin`.
- A second run ends well (tried). The error text doesn't ask for one.
- Mend: look `adm` up again after it is moved, and before any file is given. Put each one aside until there is none, or refuse before the first write. A check for two equal names in the root is enough.

**2. "Without `/adm` it isn't done" doesn't work the other way round.** `handover.rs:8-10`; decision 101; `what-users-may-not.md` ("Until it has ended the card has no `/adm`"); the page ("If the power goes in the middle there is no `/adm`"). Tried.
- A disk that had an `/adm` keeps it until the first rename. After writes 0 and 1 of the run it is still there.
- With a closed root of `r9`'s and a forged list, the list counted before the run and after both cuts. Such a disk passes for done although it was never handed over.
- A file `/adm.~old` in the root is another way. After a cut, a start with `diskfs -r` gives it the name `/adm` (tried: `Back("adm")`). It is a file, so no list counts, but the sign is gone. Today's `init` always starts with `-r`.
- The sign also doesn't last. Today's `init` serves with `-a` (`user/init/src/main.rs:293`). So after the hand-over anybody can set owners again, while `/adm` stays and looks done (read).
- Today's `init` doesn't look at `/adm` at all, so it serves a disk that was cut half way as before (read).
- Mend:
  - Correct the three texts: a missing `/adm` means not done, but one that is there proves nothing.
  - T10 needs a sign that only this step writes, or must be told what it can't conclude.
  - Tell the user when to do it: directly before the first start with the `init` that checks, and never start an older r9 on that card afterwards.

**3. On a nearly full disk, a cut run can't be ended by the same command.** `handover.rs:26`, `:129-145`. Tried.

| free blocks before | cuts that can't be ended, of 78 |
|---|---|
| 8 | 48 |
| 9 | 48 |
| 10 | 17 (only with another name) |
| 11 | 17 (only with another name) |

- The disk had an old `/adm`, and a root whose next block needs a block of pointers. I cut after each whole write, repaired, and ran again as `r9` and as `ann`.
- The answer is "too full". The first run took blocks for the root, and the second one asks for 8 again. No file was lost.
- The disk is then half given and has no `/adm`. The texts promise that the same command does the rest.
- `ann` after `r9` also leaves `/adm.new` behind with `r9`'s texts. It is harmless, but it takes room and nobody mentions it.
- Mend: count what is really still needed (the root's slot may be there already), or ask for more at the first run than at a later one. Say in the error that removing a file helps.

**4. Nothing stops a run on a card or image that is in use.** `xtask/src/disk.rs`, `give`. Tried with a program that held a `flock` and an open-file-description write lock on byte 100, where I believe QEMU puts its own. `give --write` ran and said that all was done.
- Two writers destroy a file system. The help says "which nothing may use", but nothing checks it.
- Mend: open a block device with `O_EXCL`, which Linux refuses when it is mounted or held. Try a lock on an image.

**5. The user's text leaves out what the person needs on the day.** `what-users-may-not.md`. Read, but for the permission.
- This account is in the groups `dev` and `users`. A `/dev/sdX` normally belongs to root and `disk`, so the command as written will most likely end in "Permission denied". I tried that error on a file without the write bit, not on a device. Give the exact line, such as `sudo target/debug/xtask give …`.
- It doesn't say how to know the card. `checkpoints/S-69.md` has the size to check and the `dd` for the copy; point there.
- The run prints neither size nor partition. Printing both would catch a second r9 card. A disk without r9's file system is refused (tried with an image of zeros).
- It doesn't say that the file system is repaired first.
- It doesn't say that the contents aren't judged. A script that somebody put into `/bin` before is `r9`'s own afterwards.

**6. The last look on the host may not see the card.** `disk.rs`, `Image::read`; `handover.rs:119`. Read.
- `check_given` reads through the host's page cache, which has just had the same blocks written. A card that drops writes would pass. In r9 `hand_over` has no cache of its own.
- It looks at owners and modes. It doesn't look at the texts of the new `/adm`, nor for another `/adm`. It runs before the last rename, and nothing looks after that.
- Mend: tell the person to take the card out, put it in again, and run `fsck` and `give` without `--write`. "0 of them that others could write" and no old `/adm` then says that it is done. Or drop the cache and look once more.

**7. `-o` isn't always what `-O` does.** Tried.
- On a disk that needs a repair it counts lost files that the repair then frees. 3 of 45 cuts gave other numbers ("3 files" said, 2 given).
- By reading, "too full" can be wrong in the same way, as blocks in use by nothing count as taken.
- `xtask give --write` prints "8 to repair first" after it has repaired, and neither form lists what was wrong. `diskfs -O` does list it.
- Mend: say that the numbers may change with the repair, and print the findings.

**8. Smaller things**
- `adm.old` to `adm.old999` all taken: the error is only "file already exists". Nothing is written (tried).
- An unreadable block in a file of an old `/adm` stops every run with "disk error" (tried), before anything is written, as `find_own` reads the text (read). Mend: what can't be read isn't "own", so put it aside.
- In r9 each inode is a read of its own block, twice over: 4.3 million reads for an empty disk of 32 GB (tried, counted). That is about 67,000 for a 512 MiB card. `hand_over` in `user/diskfs/src/main.rs` doesn't use the `Cache` that `start` uses, and prints nothing meanwhile. Somebody may think that it hangs.
- `-o` in r9 opens the disk to write, so a locked card can't be asked (read).

## What holds

**Files** (tried)
- 1052 cuts, after each write and with parts of its sectors. The disks had no `/adm`, a forged one, a file, one with only the step's own texts, or one with a directory in it, with `adm.new` and `adm.old` taken or not. The root was `none`'s or `r9`'s, and open.
- After each cut a repair and a second run by the same or another name gave a right disk. Names, texts, times and the bits DMAPPEND, DMEXCL and DMTMP stayed. `name.~N.N`, `name.~old`, a mode of 0 and names of 255 bytes did too.
- Each failing write, flush and read was an error and could be done again. In 3 cases for each disk the error came although all was done, which is the safe side.
- Each block unreadable for good: refused, or done right.
- With 0 to 7 free blocks, or 0 to 3 free inodes, it is refused with nothing written. From 8 and 4 on it is done; it used 5 blocks.
- A directory of 3000 long names, and a root with 999 `adm.old…`, are right.

**Trust**
- Every forged `/adm` and `/adm.new` made with file operations was put aside or removed, and `eve` led nothing after the run (tried).
- `find_own` removed only the step's own texts or their beginnings, whatever the owners and modes. An empty `/adm` goes too. A `keys` with any byte in it is kept (read).
- An old `/adm` directory is closed to 700 before it is renamed, so its passwords aren't open (tried).

**The host** (tried, on images)
- Every write is followed by `fdatasync`, in the order of the library (`strace`).
- The partition `fs` is found, also with more bytes after it, and else the first partition. The length comes from a seek to the end, which works on a block device (read).
- Without `--write` the image's bytes and mtime stay. `plan_hand_over` writes nothing.
- Swapped arguments, a missing file, `none` as the user and a file without the write bit are errors.

**Open files**: I found nothing of r9 on a card that needs a file or directory open to others (read). `/tmp` is a `ramfs`, `acme` dumps to the home or `/tmp`, and there is no mail and no lock file.

**The author's tests** pass (5 of `handover`), and they can fail. They lack:
- two entries `adm`;
- a cut on a nearly full disk;
- a second run with another name after a cut;
- a flush that fails;
- a closed root with a forged list. The cut test accepts an `/adm` when nothing else has changed, so it can't see finding 2.

## Not checked

- No QEMU, gate, clippy, other architecture or board. So the selftest, and `-o`/`-O` in r9 on a partition that is served, were only read.
- A real block device or card, a mounted one, and QEMU itself holding an image.
- The time that the reads in r9 take.

My worktree is removed; it held no tracked changes, and nothing that I started still runs. My cases are in `/home/dev/code/r9/m20-t9/target/scratch/review/`: `tests/t.rs`, `src/lib.rs`, `out.txt` and `strace.txt`. `out.txt` is without the last case, `closed_and_forged`, which I added later. The paths in `Cargo.toml` point at the removed worktree. I had read the commit's code before I wrote the cases, but not `tests/handover.rs`.

## What was done (by the author)

- 1: two entries of one name that begins with `adm` are refused before the first write, and at the end the step looks up `/adm` again and reads its files and the trust in its list.
- 2: the texts say what a missing `/adm` means, and that one that is there proves nothing. The user does the step right before the first start with checks. T10's row says what `init` can't conclude.
- 3: the room that is wanted is 3 blocks, and 3 more only if the root has no place for a name, so what a cut leaves is always enough. A test cuts disks with 0 to 12 free blocks at each write, and ends each as the same and as another user. The texts for another user count as the step's own now.
- 4: a card that is mounted or in use on the PC is refused. For an image that another program has open there is no such check, and the text says so.
- 5, 6: the steps for the user have `sudo`, the size, and a second look after the card was taken out. `give` prints the size.
- 7: the findings are printed, and that the numbers may change with a repair.
- 8: all names taken has an error of its own, a text that can't be read is put aside, and each block of inodes is read once.
