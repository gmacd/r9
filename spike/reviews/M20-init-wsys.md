# Review of the mends in init and wsys

**Verdict**: can be merged. No blocker. Both faults of the second read are closed for names made in advance. A user who makes names in a loop can still keep `wsys` from starting, and spoils some windows. One sentence in the sheet is not true.

"Tried" is on QEMU virt, aarch64, at c031131 with the last reader's tool. "Read" is from the code only.

## Findings, worst first

**1. A loop of makes still keeps `wsys` from starting, and the new message widens the gap.** `user/wsys/src/main.rs:314-323`. Tried.
- `ann` made `/srv/wsys` in a loop. 8 of 8 starts failed. The last reader had 3 of 3 before this commit, so it isn't new.
- The `eprintln!` stands between the remove and the create. It writes to the console, which gives the other user more time (read; I didn't measure it).
- Mend: print after the create. Then do remove and create a few times, as `TRIES` does for the screen. A name that is gone at `path_stat` or `path_remove` should count as free, and not end the start.

**2. A start that fails may not say why.** `user/wsys/src/main.rs:159-165` with `:180` and `libr9::fail` in `main`. Tried; older than this commit.
- In 2 of the 8 failed starts the status was `hangup` and not `file already exists`. In one of these the error text was missing too, so the user sees only `was made by ann: removed`, as if all were well.
- Cause (read): when `start` returns, its files close, the server ends, and `end_group` sends `hangup` to the group. The first process is in that group and is about to print.
- Mend: print the error before the files are dropped, or have the first process ignore that note. An issue of its own is enough.

**3. The same loop on segments fails some windows.** `user/wsys/src/main.rs:398-403`. Tried.
- `ann` made the next 8 names in a loop. 3 of 8 `window` calls failed. The next one after the loop worked.
- One retry is enough for names made in advance, not for a loop. Each failure uses up one number.
- Mend: a few tries, or a name that can't be guessed. Low.

**4. The real error of a segment is still thrown away.** `user/wsys/src/main.rs:403`. Read.
- `can't make the segment of the window` is true in every case, but says nothing. With no memory, no places (`too many segments`) or no room to attach, the user no longer learns which. Before, a real lack of memory was named.
- `make` returns `&'static str`, so the text can't just be passed on. Mend: map `out of memory` and `too many segments` to texts of their own.

**5. The sheet says too much of `#g`.** `spike/reference/device-files.md`, section 5, the `open_post` line. Read.
- "and says whose it was. It does so with a name in `#g` too" reads as if `wsys` also says whose segment it took. It says nothing: the server has `/dev/null` as descriptor 2.
- Mend: "It also takes away a name in `#g` that it needs for a window, without a word."

**6. The segment mend and `init`'s mend have no automatic test.** Read. The selftest covers only `/srv/wsys`. A test for segments is cheap: as `ann`, make the next few `wsys.PID.N`, then open a window. The pid must be the server's, as in the names under `#g`.

**7. `doom` has the old fault of `wsys`.** `user/doom/src/keyboard.rs:39`, name `#g/doom.PID`. Read. If another user made it, the game has no keys. The second read lists it, but "What was done" doesn't. Mend: the same retry, or a line that it is left.

## What holds

**`init` at a halt**
- Tried, each with a halt at the first shell. Every one ended in 0.1 to 0.2 s, as a plain halt did:
  - by `ann`: silent pipe 666, 666 for mounts, 600; nothing posted, 666; a server answering with a `groups` file that names the owner's `sleep`
  - by `none`: silent pipe, 666 for mounts
  - the owner's `wsys` killed, its name left behind
  - `wsys` never started
- The owner's programs are still told. With `ann`'s name made first, then `wsys`, then a script in a window with a `sighup`: it printed its line at the halt.
- `halt-check.sh` passes in all its cases.
- `open_post` can't wait for a stranger (read). The stat of `/srv/wsys` is answered by the kernel's device, not by the server. `/dev/user` and `/dev/hostowner` are kernel files that everybody may read.
- `init` is the host's owner there (read). The first process has that user, a change of the host's owner moves its processes along, and the helper is a fork with a copy of `init`'s name space.
- New ways to fail are only a few more calls that need a little memory. The helper then ends with an error, the halt goes on, and windows aren't told. The plain open could fail so too.
- A silent server of the owner's own still costs the 10 s, as before.

**`wsys` and segments**
- With 55 names of `ann` made in advance, windows opened at once (tried). With 5 more of `none`, too.
- It can't remove a segment of its own that is in use: the number goes up before each make, and is never used again in that process (read).
- It can only hit another program's segment if that one took the name `wsys.PID.N` with this `wsys`'s pid.
- If the create fails for want of memory or places, the remove finds nothing, and the first error is kept with no second try (read).
- If `make_segment` fails after the create, the drop of the directory removes the name. Then the same holds.
- A stranger who has the old segment attached keeps that memory alone. The new segment has new memory and a new number. A late `ORCLOSE` close goes by number, so it can't take the new name away (read).

**`wsys`'s post**
- The name printed can be of a later maker than the one refused, if it changes in between. It can also be a third one that is removed. Only the text is then wrong.
- It could remove the post of another `wsys` of the owner only if two run at once, which the screen prevents.
- User names can't hold spaces, controls, `:` or `/`. Characters beyond ASCII are allowed, also those that turn the direction of text, but only the host's owner gives out names.
- A leftover of a killed `wsys` is still taken over, without a message (tried).
- A name of `none` with nothing posted is taken over, with the message (tried).

**Other places in `user/`**
- I found no other program that trusts a name made in advance, beyond those in the second read: `mount`, and `winmenu` and `textmenu` through it.
- `ramfs -s` and `diskfs -s` create and fail. `initdisk` is made before the first shell.

**Selftest**
- `squat` and `start` now show what they claim. The parent keeps the other end until `start` has returned, so the pipe is silent and not hung up.
- A `wsys` that mounts without asking whose it is would hang there, and the exact text is checked (read).
- `virt-selftest` passes on the unchanged sources, with `users: ok` and `windows: ok`.

**Texts**
- Section 4 of the sheet and the page of `ramfs` are true.
- S-107 agrees with the second read. I didn't try it again.

## Not checked

- `cargo xtask test`, clippy, riscv64, x86-64, the Pi, `desktop-check.sh`, `acme-check.sh`.
- `doom` on a machine, and S-107 by hand.
- A halt with real lack of memory, and a segment that fails for want of memory or places.
- A halt while `ann` makes `/srv/wsys` in a loop.

With the tool in the tree the selftest fails at the list of `/bin`, as `who` is one program more. That is the tool's doing.

My worktree is removed. None of my machines is running. Nothing was committed.

## What was done (by the author)

- 1, 2, 3, 4, 6, 7: S-109, before M20-T9 is merged. Until then the machine has no second user who logs in, and the code stays as it was reviewed.
- 5: the sentence is corrected.
