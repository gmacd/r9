# Review of the mends of the hand-over (M20-T9)

**Verdict**: f6779fdb can't be merged yet. Finding 1 must be mended: the second look says that all is done on a disk that isn't. Finding 2 is a new way to get stuck on a nearly full disk. Finding 3 is text, but it can cost the user their files. The other earlier findings are mended, and I found no lost file.

"Tried" is a host test of mine against the real `Fs`, or the real `xtask` on an image that I made.

## Findings, worst first

**1. The second look says "0, 0, no old `/adm`" on disks that aren't done.** `lib/diskfs/src/fs/handover.rs:151-170` (`plan`), `:235` (`find_own`); step 5 of `what-users-may-not.md`; diskfs(4); decision 101. Tried.
- **A new image that was never given.** `xtask mkfs`, then `give r9` without `--write`: 0 of 3, 0 to close, no old `/adm`. After `--write` the second look prints exactly the same lines. There was no `/adm` before.
- **A cut.** On a small disk, 25 of 27 cuts gave 0 and 0 with no `/adm` there. So if a card loses the last write, which is what step 5 is meant to catch, step 5 says that all is on the card.
- **A forged `/adm`.** `find_own` leaves its files out of the count, and doesn't look at their owners and modes. With a closed root of `r9`'s, each of these was called done:

| `/adm` | the look | the list |
|---|---|---|
| `eve nologin`, and the list for `eve` | 0, 0, no old | the machine is `eve`'s |
| `eve`'s, 777, with `r9`'s texts | 0, 0, no old | refused, as it is open |
| all texts empty | 0, 0, no old | no owner is named |
| `owner` and `users` for the "name" `r9:eve:eve\n3:x` | 0, 0, no old | **trusted, and `eve` leads `r9`** |

- A real run with `--write` put all four right. Only the look is wrong.
- Mend: let the plan say it itself, in a line of its own such as "done: nothing is left to do". It should need all of these:
  - 0 to give, 0 to close, and nothing to repair;
  - no `/adm.new` that was begun;
  - an `/adm` with exactly the three whole texts for this user, not beginnings of them;
  - `adm` as owner, group and last writer of each, with the modes 755, 644, 644 and 600.
- Step 5 and the page then ask for that line. The same exact test belongs at `:138`, where beginnings pass too.

**2. A disk that is let through can still get stuck after a cut.** `handover.rs:166`, `:175`, `:206`. Tried.
- It happens when the root has exactly one free place and 3 to 5 blocks are free. The first run is let through, as 3 blocks are enough.
- `/adm.new` takes that place. After a cut the root has no free place, so the next run asks for 6 blocks and says "too full".
- 25 of 27 to 37 cuts couldn't be ended, by `r9` or by `ann`. It was the same with and without an old `/adm`, and with roots of 7, 95 and 103 names.
- With no free place, or with two, no cut got stuck. The new test has only a root that is full.
- Mend: count the place of a begun `/adm.new`, or of an own `/adm`, as free, since the step removes those first. Test with 0, 1 and 2 free places.

**3. The steps leave out how the new r9 gets onto the card.** `what-users-may-not.md`. Read.
- The hand-over is to be "right before the first start of the r9 that checks permissions". By `checkpoints/S-69.md` a new r9 comes as a whole image: "so the whole image is changed", and "what was written to the card since is lost".
- Who does the five steps and then writes the new image has lost all files on the card, and the hand-over too. Say how the new kernel and programs get there without that, and in which order.
- Unmount: many desktops mount the card's FAT partition by themselves, also after "put it in again" in step 5. Then steps 3 and 5 should end with "Device or resource busy". Give the `umount` line, and say not to eject.
- The `dd` of S-69 copies 512 MiB. `give` prints the size of r9's part, so step 3 should say that it must be less than 512. Otherwise the copy isn't whole.
- Nobody checks the copy. Trying steps 3 to 5 on a second copy of it does that. Now it is only an aside at the end, and it should be a step before the card is written.

Would I type them on my only card? Not yet. With finding 1 mended and these lines added, yes.

**4. Smaller things**
- **A root with a hole** (a block pointer of 0). Tried. The hole counts as a free place. With 3 free blocks the run was let through, failed with "file system full" after 22 writes, and was refused after that. Only a change of the disk's own bytes makes such a root. Mend: a slot in a block that isn't there is no free place.
- **"Serve the disk with -a and remove one"** (`ERR_TWO_NAMES`) invites a loss, as nobody can tell which of the two goes. Say to rename one.
- **The T9 row in `users.md`** still says "until then the disk doesn't pass for done". That contradicts decision 101 and T10's row.
- **"A file is still another user's"** also comes when the new `/adm` can't be read back (tried, 2 blocks). It is an error, which is right, but the text misleads.

## The questions

- **Room**: 3 blocks, and 3 more, are enough for a sound disk. None was let through and then ran full. Finding 2 is about cuts, and the hole is the one exception.
- **`find_own` and the name**:
  - By reading, it can't have a file of the user's removed that says more than one short name without a space. `keys` must be empty, and the other two must be the step's texts for that name.
  - A list is never kept through it: a run removes what counts as its own. But it hides one from the second look, see finding 1.
- **`O_EXCL`**: open(2) supports it for a block device: "in use by the system (e.g., mounted)" gives EBUSY. It says nothing about a whole disk of which only a partition is mounted. As far as I know Linux refuses that too, but I haven't tried it. The page is right for Linux; on another system the flag isn't set.

## My earlier cases again (tried)

- **Two entries `adm`**: refused, nothing is written, and `eve`'s list isn't trusted afterwards. For `adm.new` and `adm.old` I ran only the author's test, which passes.
- **Nearly full, root without a free place**: 0 of 78 cuts stuck for each of 8 to 11 free blocks, by the same or another name. 0 to 5 free blocks are refused with nothing written.
- **Closed root with a forged list**: `/adm` stays trusted until the first rename, as before. Decision 101 now says that an `/adm` proves nothing.
- **Unreadable text in the old `/adm`**: it is put aside and the run ends well.
- **Failing flush, write or read**: always an error, and the next run ends it.
- **Cuts**: 1092 cuts, with no file, text, time or mark lost.
- **Reads** for 32 GB: 393,000 instead of 4.3 million.
- `give` without `--write` left the image as it was. The 8 tests of `handover` pass.

## Not checked

No QEMU, gate, clippy or board. No real block device, so EBUSY wasn't seen. The change in the selftest was only read. `lib/password` wasn't looked at.

My worktree is removed, with no tracked changes. The cases are in `/home/dev/code/r9/m20-t9/target/scratch/review2/`: `tests/two.rs` is new, `tests/t.rs` is the earlier one, and the output is in `out2.txt`. The paths in `Cargo.toml` point at the removed worktree.

## What was done (by the author)

- 1: `-o` and `give` say `all is done` in a line of its own, and only if each file is the user's and closed, nothing is to repair, no `/adm.new` is there, and `/adm` has the three whole texts for this user with their owners and modes. The end of the step looks at the same. A test has nine disks that aren't right.
- 2: the place of what the step itself removes first counts as free. The test cuts roots with 0 to 3 free places, with an old `/adm` and without, down to no free block.
- 3: the steps begin with what isn't solved yet: how a new r9 gets onto the card without a new image. That belongs to T10. Unmounting, the size of r9's part, and a second copy to try the steps on are in.
- 4: a place in a block without names doesn't count. The other texts are mended.
