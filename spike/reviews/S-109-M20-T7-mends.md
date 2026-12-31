# Review of the last mends of S-109 and M20-T7

**Verdict**
- **cd9f1b2 (S-109): can be merged.** No blocker. The race is still closed. Finding 2 is small and worth mending.
- **29b23e9 (M20-T7): can be merged**, because `init` still serves with `-a`. Finding 1 is a new hole in the other direction. Mend it before a disk is served without `-a` (T10).

"Tried" is one of:
- a host test of mine in a copy of 4c11e12, for some cases also in a copy of 808bc19 (the state before 29b23e9);
- QEMU virt with one extra program in a copy of the tree, which runs a command as another user.

"Read" is from the code only.

## Findings, worst first

**1. A power cut can now leave `eve`'s list in `adm`'s name.** 29b23e9, `lib/diskfs/src/fs.rs:688`. Tried on both versions.
- The case: root and `/adm` are closed. The list has `eve`'s text and `eve` as `muid`, so it is refused. `adm` writes a good text over it in place, without truncating. The power goes after the first write.

| Cut after | 808bc19 | 4c11e12 |
|---|---|---|
| write 1 | `adm`'s text, muid `eve`: refused | **`eve`'s text, muid `adm`: counts, `eve` leads `dev`** |
| write 2 | `adm`'s text, muid `adm` | the same |

- A disk that fails at the second write leaves the same state.
- The commit turned the hole round. `eve` over `adm` is closed now, `adm` over `eve` is open.
- It is narrow. A write after `OTRUNC` starts at length 0 and never takes this step, so `cp` isn't concerned. Decision 88 also says that an edit by `adm` accepts what is there.
- Mend: write `none` as the `muid` in the first step, and the real writer in the last. `none` is never a keeper, so both directions are refused. It costs the same one write.
- The undo has an older form of this. If the old data block can't be read, the write fails, the server goes on, and `eve`'s text has the `muid` `adm`. It was so on 808bc19 too. The mend should cover it.
- `a_text_never_has_the_name_of_another_writer` tests one direction only. Add the other.

**2. If memory runs out in the look for a mount, the bind is lost after all.** cd9f1b2, `port/src/namespace.rs:575` and `:577`. Tried by failing one allocation at a time.
- `:577` uses `is_ok_and`, so a failed lookup counts as "nothing is mounted". With `/srv/k2` bound on `/srv/k`, the failure of allocation 7, 8 or 9 let the create succeed. `unmount /srv/k` then said `not mounted`. That is finding 2 of the earlier review again.
- `:575` uses `.ok()?`, so a lack of memory in `place_to_create` becomes an open. The error was `file already exists` and not `out of memory` (allocations 3 to 5 with no bind, 4 to 6 with one).
- An interrupt goes the same two ways, where `#s` is bound in a directory of a 9P server (read).
- So the doc comment of `create` ("so does a create that is interrupted or has no memory") and point 6 of "What was done" in S-109.md aren't quite true.
- Mend: have `place_to_replace` return `Result<Option<_>>`. Pass on `ERR_NOMEM` and `ERR_INTERRUPTED` from both lookups.

**3. The report speaks of a list where there is none.** 29b23e9, `fs.rs:28`. Tried, also on QEMU.
- A disk with a root of 777 and no `/adm` says "others could have changed the list ... Read the list before you mend that". There is no list to read.
- The user's card is such a disk today. It would say so at the first start with the checks on.
- Mend: a text of its own for a missing list, such as "there is none, and others could have removed it".

**4. Three texts still say that no list means the default.** Read.
- `spike/reference/users.md:330`: "Without the file each user leads their own group". That holds only where the root, and `/adm` if it is there, are closed and a keeper's.
- The module comment of `user/diskfs/src/main.rs`: "Without it each user is alone in the group of their own name". It doesn't say that nobody leads on an open disk.
- The page `diskfs(4)` doesn't mention a missing list at all.

**5. The test for "said again" doesn't test its mend.** 29b23e9, `lib/diskfs/src/tests/ops.rs:872`; the mend is `fs.rs:290`. Tried.
- The added lines set `known_groups = None` first, so the look never takes the early return that was mended. The same steps pass on 808bc19.
- With the list left as known, 808bc19 is silent the second time and 4c11e12 speaks. So the mend works.
- Mend: leave out that `known_groups = None` before the good look.

**6. After a read error the older fault isn't said again.** `fs.rs:290`. Tried.
- Open root (said), read error (said), good look with the root still open: silent. The open root stays unsaid until something else changes.
- The comment of `set_report` says "once until that is another thing", and it was another thing in between. Either say it again or say so in the comment.

**7. `diskfs -s` over a name of another user has no test, and its comment is out of date.** cd9f1b2, `user/diskfs/src/main.rs:155` and `:9`.
- `user/selftest` uses `-s` only with free names.
- "Neither is done when `/srv` has the name already" is no longer true for the host's owner and another user's name.

**8. Small.**
- Decision 100 says that a name with a mount on it "exists, as before". With a post of mode 600 of `ann`'s the error is `permission denied` (tried with `diskfs -s`). "It is opened, as before" would be true.
- That error comes after the check of the disk and the start of the server, and reads `diskfs: /tmp/img: permission denied`. It names the image and not the post (tried).
- The `mkfs` test compares with `mode & 0o755`. It can fail only where the host's umask leaves group or other write bits, as here (002). With 022 it can't. A `chmod 666` of one file in the test would settle it.

I don't think decision 88 is wrong. A rule by owners and modes can only guard, and one step with the disk not served is the right place for the rest.

## What holds

**`create`**
- Nothing changes unless the name found is a post or a segment's directory and the caller is the host's owner (read).
- `#s/x` with a bind on it: `file already exists`, and the bind stays (tried).
- A union of `#s` twice: the name is replaced in its place. A post bound on `/dev/null`: opened, as before (tried).
- `is_same_device` is enough. `#s` has one directory. In `#g` only the root makes files, and a segment's directory refuses. A union of `#g` and a segment with `MCREATE` gave `permission denied`, with the old file left (tried).
- A mode or a directory that the device refuses still ends in the error of the open (tried).
- The race is closed. `ann` removed, made, or removed and made the name at each point where the create can be interrupted: 21 points with the name free, 35 with it taken. The create always worked, and the name was always the owner's (tried).

**`diskfs -s`** (tried on QEMU, but for the boot)
- The host's owner takes a name of `ann`'s and one of `none`'s. A name of their own is refused.
- `ann` is refused for the owner's name and for `none`'s.
- At boot the two files in `/dev` are read only if the name is there, so `init` is as before (read).

**`write`**
- `eve` over `adm`: each cut, each failing write and each unreadable block leaves the old text or the `muid` `eve` (tried).
- A failure in the new first step changes no text. If the write or the flush fails, all changes end. If the read of the inode fails, the server goes on and nothing has changed.
- Cost: 3 writes in place of 2, only when the writer changes and old bytes are overwritten. An append and a truncation cost nothing more (tried).
- Neither `disk-check.sh` nor `reads-check.sh` measures it. Each has one user, and copies to new or truncated files (read).

**Groups**
- A disk without `/adm` is still served with the checks on. Each user stays in their own group, and owners keep all their rights. Only leading a group is lost, and only while the root is open.
- A new disk of `diskfs -f` or `mkfs` has a root of 755, so it has the default and says nothing.
- With `-a` the list isn't looked at, so today's boots say nothing new (read).

**`mkfs`**: nothing in the repo relies on those bits. The card's own files are made 755 and 644, and the check scripts don't look at modes (read).

**The other new tests** can fail without their mends: the union and bind test, the closed post, the missing list (read), and the cut test (its case fails on 808bc19, tried).

**Checks on 4c11e12**: `cargo test -p port -p diskfs -p fileserver -p xtask` passes.

## Not checked

- The gate, clippy, `cargo fmt`, x86-64, riscv64, the board, and `disk-check.sh`, `reads-check.sh`, `card-check.sh` as runs.
- An interrupt in `place_to_replace` was read, not tried.
- `diskfs -s` at a real boot with a name already taken.
- `ed` and `acme` as writers in place. I only know that a truncating write is safe.
- The rest of T7 and S-109, as asked.

One slip: I ran the `diskfs` cases once without the machine lock, a few seconds of host tests. All other builds and runs held it.

My worktree is removed, no process of mine is left, nothing was committed. The cases, scripts and outputs are in `/home/dev/code/r9/integrate11/target/scratch/review-i11/`. The paths in `run.sh` and `boot.sh` point at the removed worktree. I read both commits' code before I noted my cases, and the new tests only after that.

## What was done (by the author)

- 1: a text of somebody else's is `none`'s before it is written over, and the writer's once that is done. After a failed write it stays `none`'s. The test has both directions, each cut, each failing write and each block that can't be read.
- 2: both lookups pass on a lack of memory and an interrupt. The test of a bind on the name has each allocation fail in turn.
- 3: a missing list has a text of its own.
- 4: done.
- 5, 6: after a read error the next look says again what is wrong. The test has the order that the reader gave.
- 7: `selftest` has another user take the name before `diskfs -s`, and the comment is right.
- 8: decision 100 and the `mkfs` test. That the error of a post names the image and not the post stays.
