# Review of the mends of newuser, login and passwd of M20-T9

Verdict: after findings 1 to 4. Finding 5 is a small mend and belongs here too.

Reviewed: 8baf1343 against 60ba123b. "Tried" means tried in QEMU (`virt`) with my own program. "Read" means only read.

The old attacks for findings 1, 2, 3, 5, 6 and 9 no longer work. The first form of 4 no longer works either. The mend for 8 has no effect.

## Findings

**1. `passwd` loses all other passwords when the list is put aside. Tried.**
- I gave `keys` the name `keys.~old`, as a cut or a kill in the middle of a save leaves it. The list had `ann` and `r9`. After `passwd ann` it had only `ann`.
- How it goes:
  - `read_list(KEYS)` says "not found", and `passwd` now takes that for an empty list.
  - `NewFile::create` then calls `finish_replace`, which gives the old list its name back.
  - The new list, with one line, takes its place.
- By reading, two `passwd` at once can do the same: one reads while the other has the list aside. It didn't happen in 12 rounds, but the time is short.
- Before this change it was safe, as `passwd` ended with an error.
- Mend: call `finish_replace(KEYS)` before the list is read, as its doc comment asks. Take the list as empty only if it is missing after that.
- `newuser` needs the same for `USERS`. With `users.~old` it says `file does not exist` at each run (tried), so there "the same command does what is missing" is untrue.

**2. `NewFile::reopen` can open another user's file, and the secret is written there. Tried, at the first swap.**
- `reopen` goes by the path. Whoever can write the directory can put another file there. Before the change all was written through the descriptor of the user's own file, so this leak is new.
- What I did:
  - `/pub` was 775 with the group `pub`, and `bob` was in it.
  - `ann` led a group `proj`, with `bob` in it.
  - `ann` saved a file of mode 660 and group `ann`.
  - `bob` renamed `private.~N.0` away and gave that name to a file of his own, with the group `proj`.
- `ann` leads `proj`, so her `wstat` on his file was allowed, and so was the open. Her text went into his file, which then became `private`. `bob` owned it and read it. Her save reported success.
- With mode 600 I didn't get it: in the last try `bob` made no swap at all, so that shows little. By reading it needs a swap after the exclusive bit is set and before the open. Without a group like `proj` he must also swap back before the last `wstat`.
- Mend:
  - Set the mode with the exclusive bit through the descriptor, before it is closed.
  - After the open compare the new descriptor's stat with that of the first (`is_same_file`), and fail if they differ.
  - Set the last mode through the new descriptor.
  - Nothing is then written to a file that isn't the user's own.

**3. `^C` still skips the pause after a wrong password. Tried.**
- `login` ended after 708 ms, as before. The only change is that it now says `login incorrect`.
- The handler takes the note, but the note still ends the `sleep` call, which then returns `false`. `login` doesn't look at that and goes on to the end.
- Mend: sleep until a time by `nsec`, in a loop, as long as `sleep` returns `false`. Add a selftest that sends the note and checks that the end comes no sooner than 2000 ms after the start. That is a lower bound, so a slow host can't break it.

**4. `newuser` looks at one disk and changes another. Tried.**
- The checks read `/n/disk` in the caller's name space. The steps mount `/srv/disk`. `passwd` looks again as `adm`, but `newuser` doesn't.
- I bound another tree on `/n/disk`. On `/srv/disk` the group `dev` had `bob` in it. `newuser dev` said it was done, and made `/usr/dev` there. So the check for others in the group was passed by, and `/usr` was open to `bob` for a moment.
- It takes the host's owner to have something else on `/n/disk`, such as a card that is being mended.
- Mend: do all the looking in the name space of the steps. For example, have the program call `become_user` for the owner itself first, and then look.

**5. A user can keep their rights in a process of `none`. Tried.**
- `newuser` refuses if the user has a process. But a process may become `none` and keep its name space, and with it the user's mount.
- `eli` had a line and no home, and left such a process. `newuser eli` ran, and the process of `none` renamed `/usr/r9` and made another.
- It needs a user who could log in before they had a home. That is a line made by hand, or a run that ended with "not finished" and was followed by `passwd`. `login` lets such a user in.
- Mend: have `passwd` or `login` refuse a user without a home, so that nobody can have a mount before `newuser` is done. Or refuse in `newuser` if the user has a password already and no home.

**6. Small things. Read, but where it says tried.**
- `check_list` and `diskfs` differ, see answer 3.
- After a kill, files such as `users.~N.0` stay in `/adm` (tried). `diskfs -r` removes them. `diskfs(4)` says "Keep no old lists in /adm", so `newuser(1)` could name it.
- If the owner of the machine is in a user's group on purpose, `newuser` takes that for a cut and takes them out.
- `login(1)` doesn't say what `^C` does.

## Answers

**1. The attacks on `newuser`**
- A home of somebody else's: refused, and nothing changed (tried).
- A group with others: refused, unless finding 4 applies (tried).
- `/usr` with the group `staff` and mode 775: both came back (tried). After a cut it gets the owner's group and loses the group's write, as the sheet says of the group.
- Kills at 24 delays, half meant for the child. Nine hit while it ran.
  - `/usr` was left open in four of them.
  - The second run closed `/usr` in all of these, took the owner out of the line and made the home.
  - None hit the moment in which the list is aside. That one is finding 1.
- A failed step:
  - Two kills hit only a child. Both times `/usr` was closed at the end, and a second run finished.
  - By reading, a full disk or a full table of open files in the third step now ends closed too, as a `wstat` needs neither.
  - If the closing itself fails, for example as no process can be made, `/usr` stays open and the program says "not finished".
- A list that comes to exactly 65536 bytes with the new line: works. One byte more: refused, and nothing changed (tried).
- Between the checks and the first step:
  - The lists can be changed only by `adm` and the owner of the root.
  - A process of the user can start only by way of the host's owner, for example a login at another console. That gap is small and I would leave it.
  - Findings 4 and 5 are the real gaps.
- The list that `bob` changed last: `newuser` and `login` both refuse it, and `bob` still can't read the file of `grp` (tried).

**2. `NewFile::reopen`**
- The first attack fails. `bob` opened the new file early, `ann`'s open was refused, and she wrote the old file in place. He read nothing (tried).
- The leader between the change of the group and the exclusive bit: harmless. He no longer leads the new group, so he can't change the mode. If he opens the file by a mode that he set before, `ann`'s open is refused.
- Removing the file: "not found", and the old file is written in place. Renaming or replacing it: finding 2.
- A server that refuses the exclusive bit: the old file is written in place. That is safe for secrets, but a loss of power can then cut the file short. The doc comment of `NewFile` should say so.
- A server that takes the bit and doesn't keep to it isn't noticed. `diskfs` and `ramfs` both use `lib/fileserver`, which keeps to it.

**3. `check_list` against `find_groups`**
- The rule for the root, `/adm`, the list and the last changer is the same. Differences:
  - A list that is put aside: `diskfs` keeps the groups of before and says so. `check_list` passes it as missing. That is finding 1.
  - A missing `/adm`: `diskfs` goes on without groups, `check_list` fails. That is right for these programs.
  - An owner of the root with an empty or a bad name: `diskfs` refuses it by `is_user`. `check_list` refuses only `none`. Use `is_user` in both.
  - A list over 64 KB: `diskfs` doesn't use it, while `login` and `passwd` take up to 1 MB. Use `GROUPS_MAX` for `USERS` there too.
  - `check_list` goes by paths in the name space of whoever calls it. That is finding 4.
- Can `passwd` make an empty list and lose all: yes, finding 1.

**4. `IS_TRIED`**
- The pause: finding 3.
- The check itself can't be cut short any more (read).
- Between Enter and the store of `IS_TRIED` a `^C` ends `login` before anything was checked, so nothing is gained.
- `^C` should still reach the user's shell. The flag is false by then, and `run_apart` passes the note on. The child has no handlers, and `rc` asks for the interrupt key itself. I only read that.

**5. Tests, pages and sheet**
- The test of a cut now starts from states that a cut does leave. Those of a foreign home, a group with others and an open list of passwords do what they say.
- Not tested: a step that fails, the refusal for a user with a process, a `/usr` with its own group and mode, `reopen`, `^C` in the pause, a missing list, a list that is aside.
- `passwords.rs` is right in form: it runs the example of RFC 9106 and a password of the usual cost. I didn't compare the 32 bytes with the RFC.
- Untrue until mended:
  - `login.md`: `^C` doesn't end `login` "from the end of the typing to the end of the pause" (finding 3).
  - `login.md`: "a user who has a process" is refused, as the reason given there doesn't cover finding 5.
  - `newuser(1)`: "the same command does what is missing", for a list that is aside.
  - `passwd(1)`: "A list that isn't there is made new" should say what holds for one that is aside.
- `what-users-may-not.md`: the new part agrees with what I saw, but for the two seconds, which `^C` skips.
- S-125 is right, and so is its date, before T10. I would add that `none` can do it too, as everybody can mount `/srv/disk`.

## Not checked
- The gate, clippy, the host tests, the author's selftest, x86-64 and riscv64: I ran none of them.
- A real loss of power, and the real console and windows.
- The merge e05d54f6, beyond the lines that show in the files above.
- `^C` in a user's shell after the login: only read.
- Two `newuser` at once. The page forbids it.

Left in the worktree: nothing in the tracked tree. It is clean, detached at 8baf1343. My program is kept in `target/keep/probe`, which git ignores, with the logs in `target/probe`. To run it, copy it to `user/probe` and add `"probe"` to the members in `user/Cargo.toml`. `probe third` runs the tries for findings 1, 3 and 5, the kills and the lists. `probe fourth` runs those for 2 and 4.

## What was done (by the author)

1. Mended. `passwd` did so already one commit after the reviewed one: it finishes a replacement that a cut left before it reads the list. `newuser` now does the same for the list of users, and the selftest starts one of its cuts with that list aside. Two `passwd` at once stay as they are: the time is short, and only the host's owner can run it.
2. Mended as proposed: the mode with the exclusive bit is set through the first descriptor, the file that is opened again must be the same one, and the last mode is set through the new descriptor.
3. Mended: the pause lasts until a time. The selftest sends interrupts all through it and looks at the lower bound.
4. Mended: `newuser` takes the name space of its steps before it looks at anything.
5. Mended in `login`: who has no home of their own isn't let in, but for the owner of the disk.
6. `check_list` refuses an empty owner of the root. `login` and `passwd` take a list of users no longer than `diskfs` does. The pages say what a stop leaves in `/adm`, what `^C` does, and that an owner of the machine is taken out of the user's group.

The selftest also logs a user in who has no home, and runs `newuser` with another tree at `/n/disk`. Not tested: another file put in the place of the new one.
