# Review of the checks of permissions (M20-T6)

## Verdict

**Mend findings 1 to 3 first, then merge.** I found no way around the permission bits. My own model of the table agreed with the server on 60,000 random requests, except for finding 1. The faults are one wrong result in a wstat, commented lines in `/adm/users` that still count, and a wstat that now searches the whole directory, with the checks off too.

## Findings, worst first

**1. A wstat with a new length and the present mtime doesn't do what it says.** `lib/fileserver/src/server.rs`, `wstat`. Tried on `diskfs` and `memfs`, checks off.
- The file has mtime 100. At time 200, `length 0, mtime 100` is granted, and the mtime becomes 200.
- The equal mtime is turned into "don't touch", and then the new length sets the time. `stat(5)` says that if the request succeeds, all changes were made.
- By reading: with the checks off a present `muid` sent with a new length is lost the same way.
- No program in `user/` sends both, so nothing breaks today.
- **Mend:** when the length changes, count a given mtime or muid as a change, also if equal. Then `bob` is refused, as in S37. Don't just pass the mtime on: a member of the group could then change a file and hide it. S30 needs that exception.

**2. A commented line in `/adm/users` still gives rights.** `lib/fileserver/src/access.rs`, `Groups::find`. Tried.
- With `#dev:dev:eve:eve` before `dev:dev:cat:bob`, `eve` is a member and the leader of `dev`, and `bob` isn't a member.
- `users(6)`: lines that begin with `#` are ignored. So a group that is commented out stays in force, and hides the real line.
- No program calls `set_groups` yet, so nothing is open today.
- **Mend:** skip these lines in `find`, with a test, or give it to T7 in writing.

**3. Each wstat now reads the directory up to the file's entry, with the checks off too.** `server.rs`, `wstat` calls `tree.stat`, which calls `find_ino`. Tried.
- For the last of 400 files, a change of mode takes 92 block reads, and a sync 91. Before, it was 2 and 1, whatever the size of the directory (measured in a small one; the rest by reading the diff).
- `tar x` does three wstats for each member. `diskfs` has no cache of its own, so each read is a `pread`.
- **Mend:** pass a request that changes nothing (besides type and dev) straight on. Read the name only if the request has one. The other fields are all in the inode.

**4. Walk and open read more than they need.** `check_step`, `open` and `check`. Tried: block reads, checks off, small directories.

| Request | Before | Now |
|---|---|---|
| walk, one name / three names | 8 / 20 | 10 / 26 |
| open / with truncate / with remove on close | 4 / 6 / 4 | 5 / 7 / 8 |
| create / remove | 14 / 8 | 15 / 11 |
| wstat of the mode / sync | 2 / 1 | 5 / 4 |

- **Mend:** return at once from `check`, `check_above` and `check_step` when the checks are off. With them on, use the `Access` that was just read; that saves one read for each name and each open.

**5. An error of the disk can leave half a request.** Tried, by failing each read and write in turn. By the diff this is older than the commit, so it needn't hold it up.
- `wstat` with name, mode, length and mtime: a failed read late in the request leaves the file cut and its mode changed, with the old name. The disk goes on after that. `diskfs/src/fs.rs:658-664` reads the directory only after `resize`; read it before.
- `create`: a failed read near the end leaves the new file there, though the reply is an error. `finish_open` closes it and doesn't remove it.
- An open with truncate can empty the file and then fail. A remove can remove it and then fail.
- Failed writes also leave parts, but they stop all further changes, as documented.

**6. Small things** (read)
- `fs.rs:612`: "The muid is the user of `by` when `wanted` has none" is no longer true. It holds only when length or mtime changes.
- An attach that fails for want of room still uses one of the 64 places for users (`attach` calls `user` before `put_fid`).
- With `w` and no `x` on a directory, a create still tells that a name exists. That follows from C1 and C8. The table should say so beside W8.

## The table

**It contradicts itself**
- Line 6 says that "Today" still holds for programs with the checks off. It doesn't for S3, S4, S14, S30, M2 and M5: those changed for them too, and section 8 says so for S3. Line 10 gives a second meaning of "Today". Say "before T6", and drop line 6's last sentence.
- Section 8's list of what stays refused lacks S43 (the root's name), R9, W9, W12, W13, A3, A5, U3 and U4.
- S30 against S37: see finding 1.
- Section 1: "leads it only if the line names them or no other" doesn't say whether being named as a member is enough. The code says yes only when the leader field is empty.

**Against the manual**
- `open(5)` says that later changes of permission don't affect the ability to "remove an open file". R8 refuses that without remove on close. `remove(5)` supports R8. Mark R8 as r9's choice.
- I found no other contradiction in the rules for permission.

**Lines that the code gets wrong:** only S30 together with a new length.

**Lines without a test, or with half of one**

| Line | What is missing |
|---|---|
| Section 1 | `none` listed as member or leader in the file (my model tried it: holds) |
| O17 | walk, stat, remove and wstat on an exclusive file that is open |
| C15 | 02000 (my model tried it in a create: refused) |
| S31 | one's own name as the group, without a line for it |
| S32 | mode and mtime of a file removed while open |
| S42 | the error text; the tests ask only that it fails (my model checked it: right) |
| S45 | the exclusive bit set by a leader |
| M1 | a file emptied by an open, and one lengthened |
| S13 | that a sync reaches the device |

## What changes with the checks off

- An append-only file keeps its length. An equal value changes no version, mtime or muid. Type and dev aren't refused. An empty write never reaches the tree, so it succeeds on a read-only disk too. A directory takes length 0. On `diskfs`, mode, group and name leave the muid.
- I found no program that relied on the old ways. `chmod`, `touch`, `mv`, `tar`, `acme` and `libr9` set only name, mode, mtime, gid or uid. A search for wstat calls found none in `cp`, `dd` or the C library. Only `selftest` sets a length, on ordinary files.

## What holds

- Tried with random owners, groups, modes and users, `zed`, `dev` and a user called `bob,ann` among them: open in all modes, create, remove, walk, and wstat of up to three fields. Every refusal had the right kind of error and left both files and the directory as they were. The disk checked clean at the end.
- Names with `:` or `,` match no member and no group but their own (tried in part, and read).
- Read: remove on close goes by the file and not the name. The user stays with the fid. An exclusive file isn't taken by a refused open. Path numbers aren't soon used again.
- All tests of `fileserver`, `memfs` and `diskfs` pass. The new code has no inline comments.

## What I did not check

- Clippy, the builds for the three architectures, and `selftest`; no virtual machine was started.
- Very long lists of groups: read only. Each check goes through the whole text, up to three times for a leader.
- Time on a real card: I counted reads, not seconds. `memfs` with the checks on: read only.

For the "before" numbers I exported the parent commit into `target/scratch` and deleted it again. The tree is clean. My files are in `/home/dev/code/r9/m20-t6/target/scratch/`: `review-cases.txt` (written before I read the tests), `review.rs`, `cost.rs` and `review_large.rs`.

## What was done about it

By the author, 2026-12-30. The mends were not reviewed again.

- 1: with a new length a given mtime or `muid` counts as a change, also if equal. 2: lines with `#` are skipped.
- 3, 4: the tree gives all that the inode holds in one read, in place of the qid and the mode by themselves. The directory is read for a wstat only if it has a name. With the checks off nothing is read for them. A test has 10 block reads as the most for a change among 400 files.
- 5: `diskfs` reads the inode of the directory before it changes the file, but the blocks of the entry again after it, so a read that fails there still leaves the change half done (second reader). And a create that fails after the file is made removes it. An open with truncate, and a remove, can still fail after the change, when the disk does.
- 6 and the table: corrected. Tests were added for the lines that had none, but for S13: that a sync reaches the device is tested in `diskfs` alone.
