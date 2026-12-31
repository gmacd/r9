# Review of passwd, newuser, login and chgrp of M20-T9

Verdict: after findings 1 to 4. The rest can follow, but 5 and 6 are small and belong here.

"Tried" means tried in QEMU (`virt`) with my own program, on a disk made by `diskfs -f` and `-O r9` and served with its checks. "Read" means only read.

## Findings

**1. `newuser` leaves `/usr` open for good when a step fails, and the new user can then become the host's owner. Tried.**
- `as_user` in `user/newuser/src/main.rs` ends the whole program when a child fails. So if the third step fails, the fourth, which closes `/usr`, never runs.
- An easy cause: `/usr/ann` is there and is `r9`'s, by a `mkdir`. `newuser ann` says `/n/disk/usr/ann: bad argument`. `/usr` stays 775 with the group `ann`, and `ann` is in the list.
- A second run fails the same way, so "the same command does what is missing" is not true.
- `passwd ann` works after that. `ann` logged in, renamed `/usr/r9`, made a new one and wrote `lib/profile` there. At the next login of `r9` that profile ran as `r9`.
- By reading, a disk or an open-file table (finding 7) that fills up between steps 2 and 3 does the same.
- Mend:
  - Look at `/usr/name` and its `tmp` before anything is changed. Refuse if one is there and isn't a directory of that user.
  - Have `as_user` return its error. Always run the closing step and the one that takes the owner out, and only then report.

**2. `newuser` opens `/usr` to whoever is in a group of that name already. Tried.**
- The list had `5:dev::bob`. A process of `bob`'s tried in a loop to rename `/usr/r9` while `r9` ran `newuser dev`. It succeeded at the first run, and `/usr/r9` was then a directory of `bob`'s. `newuser` reported success.
- By reading, the same holds for a second run for a user who is logged in. `ann` can remove her own `tmp`, so that `newuser ann` no longer says "is a user already", and wait. The sheet's "No process of that user exists yet" is true only of a new name.
- Mend:
  - If the line is there, go on only if its leader and members are nobody but the user and the host's owner. Otherwise refuse and change nothing.
  - If the home is there and only `tmp` is missing, `/usr` need not be opened at all.
  - Refuse while a process of that user lives.

**3. A cut in the middle is not ended by a second run, and a closed window is such a cut. Tried.**
- `newuser` holds off only `interrupt`. A `hangup`, which `wsys` sends when a window is deleted, ended it with `/usr` at 775 and the group `cat`. A `kill` did the same. It stays so until somebody runs it again.
- The second run closed `/usr` but left the line as `7:cat:cat:r9`. `was_member` is true after every real cut, as step 1 has put the owner there. So the owner stays a member for good. A third run says "is a user already".
- The selftest doesn't see this. It opens `/usr` by hand with a list that lacks the owner, and no cut leaves that state.
- Mend:
  - Hold off `hangup` too.
  - Always take the owner out of a line whose leader is the user, and count "owner still in the line" as unfinished work.
  - Have the selftest start from a list with the owner in the line.

**4. S-108: while a file is saved, the leader of the directory's group can open the new one. Tried, twice out of two.**
- `NewFile::beside` in `user/libr9/src/newfile.rs` makes the new file with the directory's group. `first_mode` gives that group no bits, but a group's leader may change the mode (S5 in `permissions.md`).
- `/pub` was 775 with the group `pub`, which `bob` leads. `ann` saved her file of mode 600 and group `ann` there. `bob` set 666 on `private.~N.0`, opened it before the group changed, and read the new content through that descriptor. The final file looks right, 600 `ann ann`.
- The old file was closed to `bob`, so the answer to "is there a moment" is yes. It was no better before S-108.
- Mend, from the server's own rules O11 and O18; I haven't tried it:
  - Make the file with the exclusive bit, and set the group.
  - Set the mode again with the exclusive bit, close, and open again. The open is refused if anybody else still has the file open.
  - Write only after that, and take the bit off at the end.
  - Where a server refuses the bit, say in the doc comment what remains.

**5. `newuser` makes a list trusted that `diskfs` had refused. Tried.**
- `/adm/users` was 644 and `adm`'s, but `bob` had changed it last and put himself in `grp`. `diskfs` said so and used no groups, and `bob` couldn't read a file of `grp`.
- After `newuser eve` the last changer was `adm`. The list counted, and `bob` read the file.
- The page `diskfs(4)` warns of this for an edit by hand. `newuser` does it without a word.
- Mend: refuse if the last changer of the list is neither `adm` nor the owner of the root, or if the list, `/adm` or the root is open to others.

**6. `login` doesn't look at who changed the lists last. Tried.**
- `/adm/keys` was 600 `adm adm`, with a line for `r9` that `bob` had written. `login r9` let in who knew `bob`'s password. I set this up with `-a`. By reading, a list that was open to others for a while and then closed by `chmod` is the same, as a change of mode leaves the last changer.
- `check` in `user/login/src/main.rs` also doesn't look at the root. With the root at 777, `login` still let `ann` in (tried). Who can write there can rename `/adm`, and put an older directory of `adm`'s in its place (read).
- Mend: check the last changer of the three files, and the owner and the mode of the root, by the rule that `diskfs` uses for its list.

**7. Any user can keep everybody else from the disk, the host's owner too. Tried.**
- `diskfs` has room for 256 open files (`NOPEN` in `lib/diskfs/src/fs.rs`), and keeps none for the owner. Six processes of `ann`'s took them all. Then `login r9`, `passwd` and `newuser` all ended with `too many open files`.
- With `/srv/disk` at 666 `none` can mount too. By reading, `none` needs 256 different files that it may open.
- The kernel keeps places for the host's owner in its own tables (`users.md` 7.3). The server has no such thing.
- Mend: a limit for each user, or some places that only the owner of the root and `adm` can take. The same for the 4096 fids. If not here, then an issue that is done before T10.

**8. `^C` skips the pause after a wrong password. Tried with a note to the group.**
- `login` has no handler while it sleeps. The note ended it after 705 ms in place of about 2200. With `init` starting it again, a try costs only the hash.
- Mend: hold off `interrupt` from the end of the typing to the end of the pause. Or let `init` do the pausing in T10, and say so in the sheet.

**9. Without `/adm/keys` nobody can set a password or log in. Tried.**
- `passwd` asks twice and then says `file does not exist`. The mode given to `NewFile::create` in `write_keys` is therefore never used.
- By reading, a list that isn't text stops both programs for all users too. That is safe, but `passwd` can't mend it.
- Mend: take a missing list as an empty one in `passwd`. Say in `passwd(1)` how to mend a damaged one.

**10. Small things. Read.**
- `newuser` takes a list of up to 1 MB, and `diskfs` uses none over 64 KB. A line that passes that limit takes all groups away. Use the same limit.
- `close_homes` gives `/usr` the owner's group. The sheet says "the group it had".
- `spike/reference/login.md` has `passwd [name]`. The program and its page want a name.
- `newuser` doesn't look for an old line in `/adm/keys` or old files of that name. Whoever gets a used name gets both. `newuser(1)` should say so.
- Two `newuser` at once undo each other's group of `/usr`. The page should say one at a time.
- `newuser(1)` promises that the same command does what is missing. That is untrue until 1 and 3 are mended.

## Answers

**Can anybody else set a password, make a user or get a shell?**
- Not directly. All three programs refuse who isn't the host's owner, and the kernel and the modes of `/adm` hold behind that. By way of `newuser` yes: findings 1 and 2.

**What can `ann` get from `login`?**
- From a program in her login I tried `note`, `notepg`, `ctl`, `mem`, `regs`, `fd`, `text` and `segment` of the parent. All were refused. `status` and `ns` can be opened, as designed.
- Only descriptors 0 to 2 were open. By reading, the environment is new.
- By reading, the password is wiped before the shell's process is made. The checking child ends without wiping its copy, but new pages are zeroed before a program gets them, as far as I read `aarch64/src/vm.rs`.
- What she leaves running can read the console afterwards. The page says so, and T10 is to end it.

**`newuser`**
- Moments and cuts: findings 1 to 3.
- A group of that name: 2. Files that were there: 1 and 10. A list edited by hand: 5.
- With a full disk from the start it changed nothing (tried).

**`/srv/disk` open to all**
- The attach name can be believed: the kernel writes it, and a name for mounts only can't be read or written.
- New for users is what they can use up: open files (7) and space on the disk.
- I found no way to hang the server for others. By reading, a process stops only on its way to user mode, so one that reads replies for the others can't be stopped in the middle.
- By reading, a session takes 64 different user names until the server starts again. Only the host's owner can make new names.

**`login`: time and answer**
- The same. A wrong password, a user without one, an unknown name, `none`, `adm` and `a:b` took 2174 to 2224 ms with one text and one status, three rounds each.
- The check of the modes: finding 6.
- The status has the name before it (`ann: kill` was seen), so `halt` means nothing to `init`. Notes: finding 8.

**`passwd`**
- Two at once, six times: the list was whole each time and nothing was left beside it. Often one of the two ended with an error such as `file does not exist`. By reading, a password that one takes away can come back by the other, which the sheet says.
- `^C` while typing changes nothing. After that `passwd` is in another note group, so `^C` doesn't reach it (read).
- An end of the console ends it with an error (read).
- Full disk: `file system full`, the old password still worked, and nothing was left in `/adm` (tried).
- The new list is 600 from the start if the old one was. If the old one was open by hand, the new one is too for a moment, before anything is written. Who opens it then can read it later (read).

**The salt**
- Good enough. There are at least 16 key times in nanoseconds since the start, and the process number, the name and the old list besides. No clock battery is needed. The password isn't in it.

**S-108**
- Finding 4.
- An owner-only directory is safe.
- An append-only file is written in place, as before.
- For a user who isn't in the group the old file is written in place. The selftest shows that.

**T8's change (6728aa61)**
- Right, by reading. `Full` and `Kept` count and `Left` doesn't, which is correct, as such a process runs no more user code. A free slot has no space. A fork by another thread is covered, as that thread is a member itself. I found no process that is missed.
- Shared segments of `#g` don't count. `users.md` 7.3 says so.
- The test covers all three states.
- The four conflict resolutions kept both sides. I compared each side's lines with the result.

**Quality**
- The code is short and clear, and `run_apart` closes the race of an early note.
- Comments keep to PROCESS.md. I found no inline comments and no plan numbers in the new code.
- The tests of `login`, `passwd`, `chgrp` and the list do what they say. The one for a cut of `newuser` doesn't (3). Nothing tests a failed step or a group that was there.

## Not checked
- The gate, clippy, the host tests, the author's selftest, x86-64 and riscv64: I ran none of them.
- A real loss of power. I used `kill` and `hangup` in its place.
- The real console and windows. The console was a file bound over `/dev/cons`.
- The time of a password on a Pi.
- The rest of the merge 6728aa61.

My test program is still in the reviewed worktree, uncommitted: `user/probe`, with a line in `user/Cargo.toml` and `user/Cargo.lock`. Remove it before that tree is used for anything else. As it is now, `probe` at the shell runs the tries for 1, 2, 3, 5, 6, 7 and 9, the login times and two `passwd` at once. `probe second` runs the one for 4. I replaced the tries of the parent, the pause, the full disk and the open root after their run.

## What was done (by the author)

- 1 to 3: mended as proposed. `newuser` looks at the home, the group, the user's processes and the list before it changes anything. The steps that close `/usr` and take the owner out are always done. Interrupts and hangups are held off. The owner still in the line counts as a cut, and the selftest starts from both kinds of cut, with and without a home.
- 4: the new file is opened again with the exclusive bit once it has its group, before anything is written. If somebody else has it open, the old file is written in place.
- 5 and 6: `login`, `passwd` and `newuser` share one check of a list, by the rule of `diskfs`, with the root and who changed it last. `passwd` and `login` also ask that nobody else can read the passwords.
- 7: S-125, to be done before T10.
- 8: an interrupt does nothing from the end of the typing to the end of the pause.
- 9: a list that isn't there is made new. The page says what to do about a damaged one.
- 10: the limit is that of `diskfs`, `/usr` gets back the group and the mode it had, and the sheet and the pages are mended.
