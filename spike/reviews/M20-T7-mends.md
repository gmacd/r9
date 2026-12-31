# Review of the mends of M20-T7

**Verdict**: ccea167 can be merged, as `init` passes `-a` and nothing that worked is broken. The mend of the old finding 1 is not complete. An ordinary user can still get a list of theirs used in four ways. Findings 1 and 2 must be closed before any disk is served without `-a` (T9/T10). Decision 88 and `users.md` 7.5 say more than the code does, so correct those now.

"Tried" is a host test of mine against the real `Fs` and `Server`, or a boot where it says so. In each case "takes over" means: `eve` sets `r9`'s file of mode 600 to 777 (the older cases also open it).

## Findings, worst first

**1. The check looks only at the bit for others, at the moment of an attach. A list of an ordinary user is still used.** `lib/diskfs/src/fs.rs:269-298`, `new_groups`. Tried.

a) **The owner isn't looked at.** All modes are 755/755/644 and `eve`'s text is in the list:

| root | `/adm` | `users` | result |
|---|---|---|---|
| r9 | eve | eve | taken over, nothing said |
| r9 | adm | eve | taken over, nothing said |
| r9 | none | none | the text is used |
| none | none | none | the text is used |

- The whole story works too. The root is 777, and `eve` makes `/adm` (755) and `users`. The list is refused and that is said. `r9` then sets the root to 755, and at the next attach `eve`'s list counts.
- So the mend holds only until the owner does what the message asks for.

b) **A chmod doesn't end it.** The list is 646, and `eve` opens it to write. `r9` or `adm` sets it to 644. `eve`'s fid still writes (rule A1), and the next attach uses the text. The file's owner is still `adm`; only the `muid` says `eve`.

c) **The group's write bit.**
- With the group `dev` and `eve` in it, each of these is enough: root 775, `/adm` 775, or list 664. The list itself defines `dev`.
- `/adm` 775 with the group `eve` is enough too, as each user is in their own group.
- With the group `adm`, which `eve` isn't in, it was refused.

d) **The leader of the group of a closed list.** Everything is 755/644. If `eve` leads the file's group, she sets it to 666, writes, and sets it back to 644. No attach comes in between, so nothing is said. It works also when she only leads and isn't a member, and in a group without a leader. An ordinary member under another leader was refused.

What I would do:
- Refuse on 022, not on 002, for the root, `/adm` and the file. `users.md` 7.6 wants 755 and 644 anyway, so it costs nothing. The group is defined by the list that is being judged, so it can't vouch for that list.
- Require that `/adm` and the file belong to the root's owner or to `adm`, and that neither is `none`. Refuse a root of `none` too.
- Require the same of the file's `muid`. That catches b) and most of d). A user can't set a `muid` with the checks on.
- Put the owners and the `muid` into the key `known_groups`, not only the bit.
- `-g` keeps the `muid`, so a list from before is then refused until it is written again. That is right.
- T9 must not take over an `/adm` that is there. Move it away and make new files. Its row says only "with the owner and modes", not that the text may be somebody else's. `-g none r9` also makes a planted list `r9`'s own.
- Say on the page that who leads the group of `/adm/users` controls every group.
- The test `groups_that_everybody_can_change_do_not_count` (`ops.rs:797`) takes 664 as closed. It has to change.

**2. "No groups" isn't always fewer rights.** `lib/fileserver/src/access.rs`, `has_leader`; `fs.rs:290`. Tried.
- The list says `1:dev:cat:bob`, and there is a user called `dev`. With the list, `dev` can't `chmod` `r9`'s file of the group `dev`.
- When the list is emptied or refused, `dev` leads the group by the default and the `chmod` is granted. The same holds for `ann` when the list gives her group another leader.
- It takes a user with the name of a group, so it is narrow.
- Mend: a state "not usable", in which `has_leader` is false for all. The default stays for a disk that has no list.

**3. A list that is written in place counts half done, and those who are logged in feel it.** Tried.
- The file is emptied and somebody mounts: `bob` loses his group at once, on his old mount too. The file is then written: he still has no group until the next mount by anybody. If nobody mounts, that lasts. Nothing is printed, as an empty list is a good text.
- A write in several messages can be read in the middle. A line cut in `bobby` after `bob` makes `bob` the leader.
- Mend: T9's tools replace the file whole by a rename. The page says to do so (`cp`, `mv`, `ed`; not `>`), and to mount once afterwards.

**4. An error at an attach keeps the old groups in silence.** `lib/fileserver/src/server.rs:370`, `if let Ok(Some(..))`. Tried for a disk that fails to read; read for the rest.
- For a passing read error, keeping is sensible. The next attach asks again.
- "Out of memory" (`fs.rs:306` and `Groups::new`) and "damaged" are kept the same way. A user who fills the memory can put off their own removal from a group. The report isn't called.
- Mend: report these too, once. Give no groups for "damaged".
- At the start any such error ends `diskfs` (`main.rs:172`). That is the safe side, but the page doesn't say so. From T10 on, a bad block in the list means that the disk isn't mounted without `-a`.

**5. The report is once for each state of the file, not once.** Tried.
- While the list is open to all, each write followed by a mount prints a line: 100 of those gave 101 lines. It is only noise, but `main.rs` says "That is said once".
- After "bad text" and then "too long" the same line comes twice, as it should.

**6. Text**
- Decision 88 and `users.md` 7.5: "or could have put there" is false, see 1. The page and the comment in `main.rs` say only "everybody can write it", which is true.
- `main.rs`: "Without it each user is alone in the group of their own name. So it is when the list can't be used". That is true, but see 2 for what it gives.
- `users.md` 7.7: "`cardcheck` or `init` says when a card needs it" isn't there yet. T9/T10.
- `what-users-may-not.md`: I found nothing false. "Nobody else may write there" depends on 1.

## What holds

**The list is read again** (tried) after each change of the three modes both ways, after emptying, bad text, 64 KiB + 1, removal, and a directory in its place. After a read error at any of its 17 reads the next look reads it. Walk, modes, qid and text are all read within one request, so the check and the read see the same file. With the present key I found no change of text or of the bit for others that isn't noticed. An owner that changes isn't noticed, which matters once 1 is mended.

**The console** (tried in a boot of `virt`)
- Before the server starts the line comes from the program itself, after that from the server. It came once for each state, and a second mount said nothing.
- `-a` says nothing. A disk with an open root is served.
- The server closes its descriptors and opens `#c/cons` anew, which works. When `init` names another host's owner, the running server follows, as its process is renamed with the others (read).
- The write can wait, but not for good (read). The writers' lock is first come, first served. One write is at most 8 KB, about 0.7 s at 115200 baud, and is copied into the kernel before the lock, so there is no circle by way of a page from the disk. Our line itself takes about 7 ms.

**Checks off**: `main.rs` sets the checks once, before the first request, and nothing uses the groups without them. Only another user of the library who turns the checks on later would have old groups until the next attach.

**`is_user`** gives the same as the kernel's `User::new` but for `none`: tried with 3.3 million names, which are every character alone, first and last, and lengths around the limit.

**`give`**
- Through a cache, with the disk failing at each write: the check finds nothing wrong, the rest is given after a new mount, and a third run finds 0.
- In the boot, `ann,bob` and `none` are refused as new owner, and files went to `ann` and back.
- `-g` with `-a`, `-s`, `-r` or `-f` gives the usage. I found nothing left to mend.

**The table of users** (tried)
- 64 users, one gone, and `put_fid` failing twice after the place was given away: nobody takes on another's name. The other 63 made files under the right name.
- A user whose only fid is a walked or open one keeps the place.
- Every use of the number comes from a fid that is in the table, or was taken out in the same request. Requests are answered one at a time, so none waits with a number.

**The merge with S-91**: nothing is lost. Five files were changed on both sides. In `main.rs` and `lib.rs` all of both sides is there, and the difference to each parent is only the other's part and the mends. `-g` and `-f` use the disk without the cache, with a flush after each write as before. The server's last flush goes through the cache.

**`mkfs` as `r9`**: no script, expectation or test needs files of `none`. The home `/usr/none` and `$user` = `none` in `init` are only names and go with T10. `mkfs` leaves the `muid` as `r9` too.

**Checks run on ccea167, all passed**
- Tests of `diskfs` and `fileserver`, and the disk tests of `xtask`.
- `cargo fmt --check`, and `dist` for aarch64.
- `boot-check.sh virt-selftest` and `virt-8g`.

## Not checked

- The whole gate: no clippy, no riscv64 or x86-64, no full `cargo xtask test`, no `virt-typed`, no `raspi4b`, no `disk-check.sh` or other scripts, no board.
- "Out of memory" while the list is read: read only.
- A console that is busy with another's output while the server reports: read only.
- `-g` on a real card or with the power cut between sectors of a block.

My worktree is removed; it held no tracked changes. Nothing I started is still running. My cases are in `/home/dev/code/r9/m20-t7/target/scratch/review-t7b/`: `cases.txt` (written before I read the new tests), the crate `cases`, `boot.sh` and `boot.log`. The paths in `cases/Cargo.toml`, `cases/tests/t.rs` and `boot.sh` point at the removed worktree `/home/dev/code/r9/m20-t7-reader2`; change them to run it again.

## What was done (by the author)

- 1: a list is used only if the root, `/adm` and the list can't be written by the group or by others, `/adm` and the list belong to `adm` or the root's owner, one of these changed the list last, and nothing is `none`'s. The owners and the last change are part of what is compared at each look. Two states stay that `diskfs` can't see: somebody else's text that the owner or `adm` has changed since, for which T9 makes `/adm` new, and who leads the group of the list, which is on the page.
- 2: while a list can't be used nobody leads a group.
- 3: on the page. T9's tools replace the list whole.
- 4: a list on a damaged spot gives no groups, and any other error is said too, and keeps the groups. That a read error at the start ends `diskfs` is on the page.
- 5: a line comes again only when something else is wrong, or nothing was in between.
- 6: decision 88 and `users.md` say what the code does. What `cardcheck` or `init` says comes with T9 and T10.

These mends have no review of their own yet.
