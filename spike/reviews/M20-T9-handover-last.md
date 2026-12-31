# Last review of the hand-over (M20-T9)

**Verdict**: 0bfd1680 and 1eab81bd can be merged after two small mends, findings 1 and 2. I found no way for another disk to be written, and no way to lose a file. "All is done" was right on every disk that r9 itself can make. The rest are rare cases and text.

"Tried" is a host test of mine on 1eab81bd: the real `Fs`, the real `xtask` on images, and `device.rs` against a made-up `/sys` with links as Linux has them. No device was opened.

## Findings, worst first

**1. The look says "file system damaged" on a disk that only needs a repair.** `handover.rs`, `path_of`, called from `plan`. New in 1eab81bd. Tried.
- A program has a file open, `rm -r` removes its directory, and the power goes. The check finds a lost file and an unused block, both repairable, and no damage.
- The lost file is open to others, so the look wants the path of its directory. That directory is gone, so the look fails with `ERR_DAMAGED`. The result was the same when its inode had been given to another file.
- After a repair the hand-over works. But step 4 has told the person that their only card is damaged.
- `diskfs -o` uses the same code (read).
- Mend: a directory whose path can't be found is counted under "in no directory", and is no error.

**2. Step 3 fails as it is written.** `what-users-may-not.md`. Tried.
- It says to do steps 4 and 5 on the copy, "with its path in place of `/dev/sdX`". Step 5 now has `--size 16039018496`, and the copy has 512 MiB.
- The answer is "it has … bytes, and not 16039018496: is it the right one?". That alarms, and teaches people to change the number until it works.
- Mend: write out the commands for the copy, without `--size`. Say too that step 4 prints the copy's size there, and not that of step 1.

**3. Running it again on a nearly full disk that is already done can still get stuck after a cut.** Tried with 0 to 8 free places in the root, 0 to 8 free blocks, and roots of 1, 2, 12 and 13 blocks.

| `/adm` before | cuts | ended by | stuck when |
|---|---|---|---|
| none, or an old one | one | `r9` or `ann` | never |
| none, or an old one | two | either | 6 free blocks, and no free place in the root |
| the step's own | one | `r9` | `/adm` is alone in its block of the root, 0 to 2 free blocks |
| the step's own | one | `ann` | 0 to 4 free blocks, most often 0 or 1 |

- There are two causes:
  - A block of the root that is there but has no names counts as no place (`look_at_root`).
  - `remove_own` takes `owner` away first. After a cut nothing says whose `users` it is, so another name takes the directory for the user's.
- Mend: look at whether the block of the root is really there, not whether it has names. Remove `owner` last.
- This need not hold up the merge. A first run with one cut always ends, no file is lost, and the error says what to do.
- A root with a hole is now refused before anything is written.

**4. `is_complete` misses a second entry of one name inside `/adm`.** `is_made`, `find_own`. Tried.
- `/adm` had two entries `keys`, or two `users`, the second one `eve`'s, 666 and empty. The look says "all is done".
- The first entry counts, so nothing is open today. If that one is ever removed, `eve`'s takes its place.
- Only a change of the disk's own bytes makes this, and a run with `--write` puts it right.
- Mend: `is_made` wants exactly three entries.

**5. Text**
- **Step 3** says "twice", but S-69 has one command with one name, so the second copy would overwrite the first. Give a `cp` to a second name.
- **Step 6**: the name can be another one after the card was put in again. Say to look it up again.
- **Step 6** says "do step 5 again" without an end. If it doesn't say `all is done` the second time, the card is bad: use the copy.
- **Steps 1 and 2**: a built-in reader has `/dev/mmcblk0`, and its first part is `/dev/mmcblk0p1`, not `sdX1`.
- **T10's row** now says that `init` starts the shell as the host's owner when the root or `/adm` isn't right. `users.md` 7.6 says that in such a fault it "opens no shell as the owner by itself". One of the two must go. It is a decision for the user, as it makes a broken `/adm` a way to the owner's shell.

## The questions on `give`

**Can a disk that isn't the card get through?** Not that I found.

| device | `device::check` (tried) |
|---|---|
| internal SATA or NVMe disk | refused |
| USB disk that isn't "removable" | refused |
| loop, dm, eMMC | refused |
| a single partition | refused |
| a card with a mounted part, or mounted as a whole | refused |
| USB stick or reader, SD card, DVD | let through |

- What is let through is opened, and must then have the table with just `boot` and `fs`, and after that r9's file system. Nothing is written before that (read).
- With `--write` it is opened for writing before the table is looked at. That writes nothing.
- **Another r9 card of the same size** does get through. Step 5 has the size printed in it, so the size only guards against another model. `checkpoints/S-69.md` or step 1 should say to take every other card out, as `hardware/H5.md` does.

**Mounts with another number.** The check of mountinfo doesn't see btrfs (`0:35`) or dm (`253:0`) on a part of the card (tried). `O_EXCL` should refuse those, and swap, as Linux claims the device for them. That is my knowledge and not tried; open(2) says only "in use by the system". The table check stands behind it too. Looking at `holders/` in `/sys` would add dm and md cheaply, but it isn't needed.

**Is a good card refused?**
- A built-in reader works, by the type `SD`, and so does a USB reader that says it is removable.
- A USB reader that reports 0 there is refused, and there is no way around it. The message is clear, and a refusal is the safe side.
- A card whose table was changed with `prep` is refused.

**Between the check and the open** (read)
- The number, the inode and the file system of the name are compared before and after. A device that goes and comes back gets a new inode, as far as I know, so it is noticed.
- A card changed in a reader that stays keeps name and inode. But table and size are read from the open file, after the open, so they are the new card's.
- `number` agrees with Linux's way for large majors and minors (tried).

## What holds (tried)

- **`is_complete`** agreed with a check of my own after each of 24,795 cuts, 0 wrong. The four forged disks of the last review are no longer called done.
- **It is reached** after a run for each of 11 names, such as `users`, `adm.new`, 27 letters and `zoë`, also after a repair and with a file of that name in the root. It no longer comes once a password is set, which is as designed.
- **My earlier tables**, on 0bfd1680: 1092 cuts with no file, text, time or mark lost. Failing writes, flushes and reads, unreadable blocks and full disks are as before.
- **The step from outside**: `give` on an image says `all is done` only after `--write`. `/dev/null` and a directory are refused.
- **The author's tests** pass: 9 of `handover`, and those of `disk` and `device`.

**Are the steps complete?** Yes, but for the update of the card, finding 2 and the lines in finding 5. With those I would type them.

## Not checked

No QEMU, gate, clippy or board. No real device, so `O_EXCL`, EBUSY and a card that is changed are by reading and knowledge. `diskfs -o` and the selftest were only read. The larger tables of `t.rs` weren't run again on 1eab81bd, which changes only the counting there.

My worktree is removed, with no tracked changes. The cases are in `/home/dev/code/r9/m20-t9/target/scratch/review3/tests/`: `three.rs`, `device.rs` and `lost.rs` are new. `out3.txt` beside them is the first run, on 0bfd1680, in which `room_all` stopped on a mistake in my test; its corrected results are only in this report. The paths point at the removed worktree.

## What was done (by the author)

- 1: such files are counted under `no directory`. A test has that disk.
- 2, 5: the commands for the copy are written out, without a size. The other lines of the steps are mended.
- 3: a block of the root counts if it is there, with names or without, and `owner` is removed last. A test cuts a second run and ends it for another user.
- 4: `/adm` must have just three entries.
- T10's row says that it goes against 7.6: the user decides.
- The reader hasn't seen these mends, which are small.
