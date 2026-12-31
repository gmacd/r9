# Review of the trust in a list of groups

**Verdict**: 808bc19 can be merged, as `init` still passes `-a` (`user/init/src/main.rs:293`), so nothing gets worse. It isn't enough yet to serve a disk without `-a`. I got a list of `eve`'s used in four ways (1 to 4), and an old one of `adm`'s put back in a fifth (5). Close 1, 2 and 4, and warn about 3, before T9/T10. Decision 88, `users.md` 7.5 and the page still promise more than the code does.

"Tried" is a host test of mine against the real `Fs` and `Server`. "Takes over" means that `eve` can chmod `r9`'s file of mode 600.

## Findings, worst first

**1. A rename isn't seen, and T9's order leaves a window for it.** `lib/diskfs/src/fs.rs:310` (`find_groups`), the T9 row of `users.md`. Tried.

The check asks who wrote the file. It doesn't ask who put it at `/adm/users`. In a directory that is open, `eve` can rename files and directories that belong to `r9`; they keep `r9` as owner and as `muid`.
- `diskfs -g none r9` is run. `r9` copies a text of `eve`'s into `/tmp`, as `cp` does (owner and `muid` `r9`, mode 644).
- `eve` renames `/tmp/notes` to `/tmp/users`, `/adm` to `/adm1`, and `/tmp` to `/adm`.
- `r9` sets the root to 755. The list is refused, as `/adm` is still 777.
- `r9` closes "all other directories that everybody can write". **Now the list counts.** `eve` sets `r9`'s file of 600 to 666 and the root to 777.
- `r9` then makes `/adm` new, too late: the root is open again.
- It needs one file with `eve`'s text that `r9` wrote last, in a directory directly under the root.

Mend:
- Swap two steps in T9: root 755, then at once `/adm` moved away and made new, then the other directories. With that order she was refused at every step (tried).
- Better still, do the hand-over with nobody else able to mount.
- Correct "could have written it or put it there" in decision 88 and 7.5.

**2. After a time with `-a`, owners and `muid` prove nothing.** Tried.

Every disk is served with `-a` until T10. With it, any user who can mount may set owner and `muid`.
- `eve` made a list with owner and `muid` `adm`, set `/adm` to `adm`'s and 755, and gave **the root to herself**.
- `-g none r9` leaves the root hers. `r9`'s chmod of the root is refused, and hers works. Her list then counts and she takes over.
- Making `/adm` new doesn't help while she owns the root.

Mend:
- T9 must first check that the root belongs to the host's owner, and look for other files with unexpected owners.
- The page and decision 88 should say that the rule holds only for a disk that others couldn't mount with `-a`.

**3. `touch` makes `eve`'s text good, and the message leads there.** `fs.rs:28`, page lines 81-97. Tried.
- `eve` wrote the list while it was 646. It is closed and refused. `adm` runs `touch /adm/users`. The `muid` is `adm` now, her text counts, and she takes over.
- The message asks for "the last change of the list adm's", so `touch` is the obvious thing to type. Any small edit does the same.
- Decision 88 names this limit. The page and the message don't.

Mend: say in both "read it first, or make it new from a text you trust; a `touch` or an edit accepts what is there".

**4. The text is on the disk before the `muid`.** `fs.rs:681`, `write`. Tried.
- `eve` has the list open to write since before a chmod. `adm` then closes it and writes it. She writes over it, and the power goes after the first of the two writes to the disk.
- After the mount the check finds nothing wrong. The list has her text and the `muid` `adm`. She takes over.
- When the disk fails at that write and the server goes on, the file is in the same state.
- The window is narrow: only her first write after one of `adm`'s counts. She can't cause the power cut herself.
- A list that is replaced whole isn't exposed, as her fid keeps the old file.

Mend: when the writer isn't the present `muid` and bytes inside the file change, write the inode with the new `muid` first. That is one more write at each change of hands.

**5. Who leads the group of `/adm` can put an old list back.** Page line 92. Tried.
- `/adm` has the group `adm`, which `eve` leads. An older list of `adm`'s lies beside, as `users.2025`.
- She sets `/adm` to 777, renames both files, and sets it back to 755. The old list counts, nothing is said, and she takes over.
- The page warns only of the list's own group. That sentence is no longer right either: a leader who writes the list becomes its `muid`, and it is refused.
- By reading, the leader of the root's group can do the same one level up.

Mend: name the groups of the root, `/adm` and the list on the page. Keep no old lists in `/adm`.

**6. Too strict: right lists that aren't used.**
- **`cargo xtask mkfs` with files** (`xtask/src/disk.rs`, `copy_file`). Tried with the real command. It copies the host's modes. This host's umask is 002, so `adm` is 775 and `users` 664, and the list is refused. With 755 and 644 it is used. Mend: drop 022 there, or say it in the help and in T10.
- **`mv` over a list that is there** (`user/libr9/src/copy.rs`, `finish`). Read. From another directory it gives the new file the source's mode. A file that `ed` made in a `/tmp` of 777 is 666, so the list becomes 666: refused, and open to all. The page recommends `mv`. Mend: recommend `cp`, or a `chmod 644` first.
- **`diskfs -g r9 graham`**. Tried. All goes to `graham`, but the `muid` stays `r9`, so the good list is refused. That is the safe side, but the page doesn't say so under `-g`.
- **A host's owner with another name than the root's owner**. Tried. Their list is refused. T10 must keep the two the same.

**7. `eve` can turn "unknown" into the default.** `fs.rs:321`. Tried.
- The list says `1:dev:cat:bob`, and there is a user `dev`. While `/adm` or the root is open, nobody leads.
- `eve` renames the list or `/adm`. There is no list then, and `dev` leads `dev` by the default.
- An old fid with remove on close does it later too, when all is closed and the list is good.
- It is as narrow as the old finding 2: it takes a user with the name of a group.

Mend: "no list" is the default only if the root, and `/adm` if it is there, are closed and a keeper's. Otherwise unknown. That doesn't cover the old fid; a new `/adm` does.

**8. Reports.** `fs.rs:284-303`, `main.rs:174`. Tried.
- **At the start it says something untrue.** A read error prints "can't be read, so the groups stay as they were", and then `diskfs` ends. There were no groups. The page has it right.
- **A later failure can be silent.** After an error and a good look at an unchanged list, `wrong_groups` isn't cleared (the early return at line 286). The second and third failure said nothing. The comment on `set_report` says otherwise.
- **A flood is possible while the root or `/adm` is open.** Renaming `/adm` away and back, with a mount after each, gave 51 lines for 50 rounds. On a closed disk I found no way.

**9. Smaller things in the texts**
- The page gives "no text" and "written by somebody else" as reasons. It leaves out "over 64 KB" and "damaged".
- "755 or less" in the message reads as a number. "Not writable by group or others" is what is checked.
- `what-users-may-not.md` says that the directories are closed "and only then" is `/adm` made. That is the order of finding 1.

## What holds

**The rule itself** (tried)
- A list planted as `none` before `-g` is refused, as the `muid` stays `none`.
- With the checks on, `eve` couldn't set owner or `muid`, alone or with a new length.

**`muid`** (tried, but where it says read)

| Change | `muid` |
|---|---|
| write, also of the same bytes; append | the writer |
| truncate, also of an empty file or by an open to read | the user |
| new length by wstat | the user |
| no bytes; the length it has | stays |
| rename; `-g`; a name put back by `settle` | stays |
| create | the maker (read) |
| `cargo xtask mkfs` | `r9` (read) |

- A `.~old` whose last change was `eve`'s is still hers after `settle`, so it is refused.
- An exclusive file has no special case in the check (read).

**"Unknown"** (read): it grants nothing that a usable list would refuse. Membership in one's own group is the same in both, and nobody leads.

**Other points**
- A change of trust alone is noticed at the next mount, as it is part of the key (tried).
- `ed` and `cp` make a new file owned by who wrote it, with the old mode, so they give a usable list if that user is a keeper (read).
- The new tests cover each owner, mode and `muid` singly. None has a rename, a crash, a `touch`, "no list" in an open directory, or an error at the start.
- `cargo test -p diskfs -p fileserver` passes on 808bc19.

## Not checked

- No gate, clippy, boot, other architecture or board. The console was not tried on a running system.
- `cp`, `mv`, `ed` and `acme` were read, not run; of `acme` only the part that saves.
- `-g` as a program; I called `Fs::give`.
- "Out of memory" while the list is read, and a damaged list.
- An exclusive list that `eve` holds open.

My worktree is removed; it held no tracked changes. My cases are in `/home/dev/code/r9/m20-t7/target/scratch/review-t7c/`: `cases.txt`, the crate `cases`, `out.txt` (the first run, in which `a1` stopped on a mistake in my test) and `out2.txt` (`a1` corrected, and `mkfs`). I wrote the cases after reading the commit's code, and I saw the new tests before I ran them. The paths in `cases/Cargo.toml` and `cases/tests/t.rs` point at the removed worktree.

## What was done (by the author)

Three reviews found ways to get a list used, so owners and modes can't show what was done to a disk before. The rule now guards a disk that was sound. Making one sound is one step with the disk not served, which T9 has in its row.

- 1, 2: T9's row has that step in place of the list of steps. Decision 88, `users.md` 7.5, `what-users-may-not.md` and the page say what the rule doesn't show.
- 3: the message and the page say to read the list first.
- 4: who writes over a text of another's is on the disk before the text. A test cuts the power after each write.
- 5: the page names the three groups, and says to keep no old lists in `/adm`.
- 6: `mkfs` leaves out the bits for others to write, and the page recommends `cp` and `ed` and warns of `mv`. That `-g` leaves who changed a file last is part of T9's step. The host's owner and the root's owner are the same user, in T9's row.
- 7: no list is the default only where nobody else could have removed it. An old fid with remove on close stays, until T9 makes `/adm` new.
- 8: the text is true at the start too, and an error after a good look is said again. A flood stays possible while the root or `/adm` is open.
- 9: done.

These mends have no review of their own yet.
