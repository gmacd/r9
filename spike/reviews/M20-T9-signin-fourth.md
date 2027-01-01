# Fourth review of newuser, login and passwd of M20-T9

Verdict: the mends of the third look all hold. One new finding: the cut state of `/usr` stays open to
the group, and the owner's login then starts in a directory another user made, running that user's
profile as the owner. Tried, twice. It is not a hole for a machine that is never cut, and the repair
of finding 2 does not close it. Finding 1 needs a decision; the rest is small.

I tried this in seven boots of aarch64 in QEMU with my own program, at `0b5fbe3b`, the head of
`r9-spike1` with the third look's mends merged. The modes were `fourth`, `fifth`, `sixth`, `third`
(twice), `eighth` (twice) and `ninth`. The probe is the one from the earlier rounds, with two modes
added (`eighth`, `ninth`) and one mend to it (a `kill_nones` step, so that a process of `none` left
by an earlier test does not hide the none check of a later one; that is a fault of my program, not of
the machine).

## The five earlier findings

| Finding | Now | How |
|---|---|---|
| 1. `passwd` accepts a planted `keys.~old` and makes it trusted | Mended and holds: a planted list is refused after `finish_replace(KEYS)`, both with `adm`'s file of bob's and with bob's own | tried |
| 2. A process of `none` takes `/usr/r9` when a home is made again | Mended and holds: `newuser` refuses while `none` has a process, if there is no home. But the window it guards is still open in another way: finding 1 | tried |
| 3. `^C` cut the 2000 ms pause short | Mended and holds: 2175 ms and 2178 ms with one interrupt | tried |
| 4. `newuser` looked at one disk and changed another | Mended and holds: with another tree on `/n/disk` it says "dev: is a group of others already" and makes no home | tried |
| 5. A swap in a directory that bob can write in loses ann's text without an error | Left as it is, and still so: the save reports no failure and the text is gone. The limit of the directory's mode | tried |

## Findings

1. **The cut state of `/usr` is open to the group, and the owner's login starts in whatever stands at
   `/usr/r9`. A user can take the owner's home and run their own profile as the owner. Tried.**
   - After a cut of `newuser` — between `open_homes` and `close_homes` — `/usr` stands on the disk as
     `open_homes` left it: the group of the user and group write, with the owner in the user's group
     in the list. The kill battery of `third` makes this state (turns 4 and 5: "cut 775 r9 k4"). A
     failure of `make_dir` of the tmp, or of `close_homes`, also leaves it, with the message "not
     finished: do the same again once the cause is gone".
   - While that state stands, the user themself — logged in by `login`, with their own mount, no
     process of `none` needed — can rename the owner's home away and make another in its place.
   - My try (`eighth`): `newuser eli`, `passwd eli`, `passwd r9`; then the cut state, as
     `change_list` and `open_homes` would leave it (`/usr` 775 with the group `eli`, the line
     `3:eli:eli:r9`); then eli's session renamed `/usr/r9` to `r9.taken`, made `/usr/r9` and
     `/usr/r9/lib` of eli's, and put a profile there that says "pwned-by-eli". Then `login r9` with
     the right password: "pwned-by-eli" came first, `pwd` was `/n/disk/usr/r9`, and `cat /dev/user`
     was `r9`. The owner's shell ran in eli's directory with eli's profile.
   - The repair does not mend it. `newuser eli` again said "ok" while a process of `none` that eli
     left was alive — the check of `none` is only for a user with no home — and it closed `/usr`, but
     `/usr/r9` stayed eli's (`755 eli eli muid eli`). The next `login r9` still ran "pwned-by-eli".
     So the damage is lasting until the owner finds it and puts the home back by hand.
   - Why the owner gets in: `login` lets the owner of the root in without a home, because the owner
     of the root needs none. The third look read that exception and saw no hole by it ("the owner of
     the root can already do all that finding 5 gave"). That was true then: finding 5 gave whoever
     can write in a directory. Here the writer is not the owner of the root. The exception lets the
     owner in to a directory that is not theirs, and `rc -l` runs `$home/lib/profile` from it.
   - What it needs: a cut of `newuser` after the home is made and before `/usr` is closed; the
     owner to set the user's password (the normal order: "eli can log in once passwd eli has set a
     password"); and the owner to log in again. None of these is strange. The user needs nothing but
     their own login.
   - The check of `none` does not reach it: the user has a home, and the user themself does the
     taking, so there is no process of `none` to find. `has_process(name)` would refuse a repair
     while the user has a session of their own, but the attack needs no session at repair time.
   - The window is short in one way: once the owner runs `newuser` again, `/usr` is closed and no
     more takes are possible. But the take that already happened stands.
   - Mend, not tried: two that each close the road. (a) `login` should not start the owner in a
     directory that is not theirs: refuse, or say so, when `/usr/<owner>` is there but another's.
     The owner with no home still gets in, as now. (b) `newuser`, when it finds the cut state, should
     look that `/usr/<owner>` is still the owner's before it closes `/usr`, and say what it found if
     not. (a) is the one that stops the profile from running; (b) is the one that tells the owner.
     A page in `spike/reference/login.md` or in newuser(1) that the cut state is open until
     `newuser` is run again would help the owner, but it is not a mend.
   - I did not try the road by a process of `none` in the cut state: the user's own session is the
     simpler one and it worked. I did not try what else a user in the cut state can do in `/usr`:
     rename the other homes, most likely.

2. **A second line for one name, and lines that are not so, shut everybody out. Tried. This is by
   the design of the lists, and it fails shut, but the owner should know.**
   - Two lines for `ann` in `keys`, both of them right: `login ann` with the right password said
     "login incorrect" after 2185 ms. A line that is not so (`argon2id:many:passes:...`): the same.
   - A line for `eve` that is in `keys` but not in `users`: "login incorrect" after 2206 ms, with
     the right password. So `keys` alone is not enough, and `users` alone is not enough.
   - `passwd eve` with no line in `users`: "no such user", without the pause. `newuser eli` whose
     group has `carol`: "is a group of others already", and no home is made.
   - So a wrong line shuts the user out until the owner puts the list right, and there is no message
     that says which line is wrong. `diskfs` and the check of the list name the file, not the line.
     This is not a hole; it is the cost of failing shut. I would say it in newuser(1) or passwd(1)
     that a list with two lines for one name lets nobody in.

## The new parts

- **The mends of the third look, tried again at `0b5fbe3b`:**
  - **Finding 1:** a `keys.~old` of `adm`'s that bob changed last (mode 600) and one of bob's own
    (mode 666): `passwd ann` and `login r9` both refuse with "others can have changed or read it:
    see diskfs(4)", and the list is not made trusted. With the keys put aside and an honest `keys.~old`,
    `passwd ann` brings both passwords back (`r9,ann`), and 24 rounds of two `passwd` at once left
    every name in the list every time, with clean refusals ("file already exists", "another program
    replaces the file") for the losers.
  - **Finding 2:** eli with no home and a process of `none` that keeps eli's mount: `newuser eli`
    refuses with "none: has a process that must end first: it can be that user's", `/usr/r9` stays
    `755 r9 r9`, and no `r9.taken` appears. The process of `none` that an earlier test left also
    refused a later `newuser` of a user with no home — the check is there while the process lives.
  - **Finding 3:** one interrupt during the pause: "login incorrect" after 2175 ms and 2178 ms.
  - **Finding 4:** with another tree on `/n/disk`, where `dev` has bob: "dev: is a group of others
    already", and no `/usr/dev`.
  - **Finding 5:** after the swaps, `private` was bob's file of mode 644 and ann's save had reported
    no failure ("private isn't ann's after 17, 0 failed"). Bob read nothing: 3 to 5 swaps in each of
    the modes 660 and 600, and in the race bob read an empty file — `reopen`'s mark for exclusive
    use made ann's write go in place, and the file bob held was removed before anything was in it.
- **The message of finding 4 is true for all:** no home, a file of r9's, r9's directory, and `/usr`
  at 700 all give "isn't a directory of that user's that can be seen: newuser(1)" in about 170 ms,
  and a wrong name and a wrong password both give "login incorrect" after the pause. The owner with
  no home gets in, with "login: /n/disk/usr/r9: file does not exist" and then a shell of r9.
- **The kill battery, 24 turns:** every cut either finished, or said "not finished: do the same
  again once the cause is gone" or "belongs to somebody else", and the run again made the user. No
  cut left a state that shut a user out for good. Turns 4 and 5 left `/usr` open (the state of
  finding 1) and the run again closed it.
- **A list that only just fits:** a list of exactly the size limit: "ok" and a line. One more byte:
  "no room for another user", "not finished", no line, `/usr` as it was.
- **The lists that bob changed:** `diskfs` with its checks refuses to serve the disk and names
  `diskfs -r`; `login` and `newuser` say "others can have changed or read it"; bob's read of a
  secret of r9's is refused, before and after.
- **The rules of the names:** see finding 2. `passwd` of a name with no line fails at once;
  `newuser` of a group of others makes no home; a name in `keys` but not in `users` does not get in.

## Are the pages true now?

- **login(1):** the message of the home is true now for all the cases. It does not say that the
  owner gets in to a home directory that is not theirs (finding 1), and it does not say that the
  cut state of `/usr` is open until `newuser` is run again.
- **newuser(1):** true, but it does not say what the cut state leaves, or that a second line for one
  name lets nobody in. "The user must have no process" covers what became `none` since the mend of
  the third look.
- **passwd(1):** true. "refuses lists that others can have changed" is true of a list that gets its
  name back since the mend of finding 1.
- **`spike/reference/login.md`:** the sentence about a user without a home should also cover a home
  that is somebody else's (finding 1), and the sentence about processes of `none` should say that
  the check is only for a user with no home.

## Not checked

- The gate, clippy, the host's tests, the author's selftest, riscv64, x86-64, and real hardware.
- `newgroup` in the cut state, and what else a user can do in `/usr` while it is open: renaming the
  other homes, most likely, not tried.
- The road of finding 1 by a process of `none` instead of the user's own session.
- A cut between `make_dir` of the home and `make_dir` of the tmp, and so a user with no home in the
  cut state: the user can't log in then, and the road needs the owner to run `passwd` first. Read
  only.
- Whether the owner can put `/usr/r9` back by hand and whether `login` then works again: obvious by
  reading, not tried.
- Several interrupts during the pause, and setting the time during it.

## Left behind

No tracked file of `r9-spike1` is changed. The worktree `/home/dev/code/r9/signin4-review` was
detached at `0b5fbe3b`; it is removed after this review. The probe, its logs and the disk images are
under the worktree's `target/`, which git ignores, and go with it. The gate lock was taken for each
boot and let after. The board and the netboot server were not touched.