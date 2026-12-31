# Third review of newuser, login and passwd of M20-T9

Verdict: can be merged after finding 1. Finding 2 needs a mend or a true sentence in the pages and the sheet. Finding 3 needs a decision, and I would take it before T10. The rest is small.

I tried this in three boots of aarch64 in QEMU with my own program. The first was at fcac68d1. The two others were at 24416c1e, and they had the windows and typed keys.

## Your five earlier findings

| Finding | Now | How |
|---|---|---|
| 1. `passwd` lost the other passwords when `keys` was put aside | Mended: `ann,r9` before, `r9,ann` after `passwd ann` | tried |
| 2. The swap in `reopen` | Bob read nothing with mode 660 or with 600. He swapped only 2 times in each mode, so the strong evidence is the code: it is safe by reading | tried and read |
| 3. `^C` cut the pause short | Mended: 2183 ms with one interrupt | tried |
| 4. `newuser` looked at one disk and changed another | Mended: with another tree on `/n/disk` it says "dev: is a group of others already" and changes nothing | tried |
| 5. A process of `none` that keeps the user's mount | The road by `login` without a home is closed. Another road is open: finding 2 | tried |

## Findings

1. **`passwd` accepts a planted `keys.~old` and makes it a trusted list. Tried.**
   - `check_listed` looks at `keys` while it is missing, so that passes. Then `read_keys` calls `finish_replace`, which gives `keys.~old` its name. Nobody checks that file. `passwd` then writes it anew as `adm`, with mode 600.
   - My try: the disk served with `-a`, no `keys`, and a `keys.~old` with a password of bob's choice for `r9`. Then the disk served with its checks. `passwd ann` ended well. `login r9` with bob's password gave a shell of `r9`.
   - It worked with a file of `adm`'s, mode 600, that bob had changed last. It also worked with a file of bob's own, mode 666.
   - With bob's own file and mode 600, `passwd` fails with "permission denied", and `login` then refuses the list. That is safe.
   - Bob needs a moment in which he can write in `/adm`. A disk that was served with `-a` had such moments. This is the case that the check of the list is there for.
   - Mend: check after the file has its name back, as `newuser` does. Call `finish_replace(KEYS)` as `adm` first, then `check_listed`, then read. A test should plant such a file.

2. **A process of `none` can still take `/usr/r9`, if a home is made a second time. Tried.**
   - Eli has a home and leaves a process of `none` that keeps eli's mount. The owner removes eli's home and runs `newuser eli` again. `newuser` said "ok", and the process renamed `/usr/r9` while `/usr` was open to the group.
   - I started eli's process directly and not by `login`. A login with a home would leave the same process.
   - It needs the owner to remove a home and make it again without a restart in between. So it is rare.
   - `spike/reference/login.md` says "then a user can't have left one before their home is made". That isn't true for a second home.
   - Mend: refuse in `newuser` if `/usr` must be opened and any process of `none` is there. Or say in newuser(1) and in the sheet that the machine must be restarted before a home is made again.

3. **In a window, the second `^C` inside `none` or `login` brings back the owner's shell, and two shells then read the same keys. Tried, two rounds each, with the same result.**
   - The first `^C` ends `sleep`, and the inner shell stays. The second `^C` ends the second `sleep` too, but then two prompts come. After three `^C` I typed `exit` once. The shell of `r9` took it and ended, and the shell of `none` or `ann` stayed.
   - So a line that is meant for `none` can run as the host's owner.
   - Why, by reading: the new name space has the machine's `/dev/consctl`, not the window's. So the inner shell's `notegroup` goes to the wrong console. The window goes on sending notes to the outer shell's group. `rc` waits no longer at the second interrupt during one command, and for the outer shell all of `none` is one command.
   - After the outer shell had ended, `^C` reached nothing any more in that window: three commands in the shell of `none` weren't ended, also not by a second `^C`.
   - Also by reading: the inner shell's claim goes to the machine's own console, so it can take `^C` there from what the owner runs. The kernel allows it if the writer may send the group a note.
   - With plain `rc -i` in a window I also saw an additional empty prompt after the second `^C`. rc(1) describes that case. There both shells are the owner's, so it matters less.
   - It isn't a hole for ann: who ends the shell of a `login` typed at a prompt is back at the owner's prompt anyway. For `none` it is worse, as the point is not to run things as the owner.
   - Proposed mend, not tried: `run_apart`'s parent writes `notegroup` and the child's pid to its own `/dev/consctl`, which is the window's. The outer `rc` claims the keys again when its command ends. The cost: `^C` then doesn't reach a script that ran `none`, until the next prompt.

4. **`login` says "isn't there: newuser makes it" when that is false. Tried.**
   - A home that is a file, a home that is `r9`'s directory, and a `/usr` with mode 700 all give this text.
   - With `/usr` at 700 everybody but the disk's owner is locked out, and `newuser` isn't the answer.
   - Mend: three texts, or one that is true for all, such as "no home of that user's can be seen there".
   - This refusal comes in about 170 ms, without the pause, and only after a right password. Who guesses learns that the guess was right. They would learn that from a shell too, so I wouldn't change it.

5. **A swap in a directory that bob can write in still loses ann's text without an error. Tried.**
   - After the swaps `private` was bob's file, and ann's save had reported no failure. Nothing of ann's could be read.
   - Whoever can write in a directory can also replace the file later. So this is a limit of the directory's mode, and no mend is needed.

## The new parts

- **The home check:** the wrong user isn't let in by any of the homes that I tried. No home, a file, and somebody else's directory are all refused. A wrong password for a user without a home still gives "login incorrect" after 2174 ms. A home of ann's own that its mode shuts to her passes the check (read).
- **The owner's exception:** `r9` without a home gets in, with a message that the home isn't there (tried). I see no hole by it: the owner of the root can already do all that finding 5 gave.
- **`newuser` as the owner first:** arguments, console output and status were right in all my runs. It now has a note group of its own, so `^C` doesn't reach it (read). It holds interrupts off anyway while `/usr` is open.
- **`users.~old` planted by bob:** `diskfs` with its checks doesn't serve that disk and names `diskfs -r`. After `-r` the file has its name, is still marked as changed by bob, and both `diskfs` and `newuser` refuse it (tried). An honest old list beside a missing one comes back, which is the purpose.
- **The clock in the pause:** `nsec` is the monotonic clock since boot, by the comment in `port/src/syscall/process.rs`. Setting the time shouldn't move it. Read only.
- **`none` and `login` in a window, `^C`:**
  - From the owner's shell, one `^C` ended `none sleep`, `none rc -c` with two commands, and `none rc` with a script file.
  - Inside the shells of `none` and `login`, `^C` ended the first and the second `sleep`, and a `rc -c` with two commands. The second command didn't run.
  - So neither is deaf to `^C` from the start, as the program was that wrote `/dev/user` itself. They become so after finding 3.

## Are the pages true now?

- **login(1):** true, but "a user without a home" should also cover a home that is somebody else's or can't be seen. For a window it should say what finding 3 does, if that stays.
- **newuser(1):** true but for finding 2: "The user must have no process" doesn't cover what became `none`.
- **passwd(1):** "refuses lists that others can have changed" isn't true for a list that gets its name back, until finding 1 is mended.
- **`spike/reference/login.md`:** the same two sentences are wrong, on `passwd` asking the same as `login`, and on processes of `none`. That a disk with `users` put aside isn't served until `diskfs -r` is true (tried). With only `keys` put aside it is served, which the sheet doesn't deny.
- **none(1):** says that `/dev/cons` in a window is the machine's. It should add what follows for `^C`.

## Not checked

- The gate, clippy, the host's tests, the author's selftest, riscv64, x86-64, and real hardware.
- A script file run inside the shell of `none` or `login`. My file wasn't visible there, so I used `rc -c` with two commands instead.
- `^C` in `none` and `login` on the serial console, and whether `none` really takes `^C` there from the owner.
- Several interrupts during the pause, and setting the time during it.
- Kills, a hangup or `^C` during `newuser` at this commit. The 24 kills were at 8baf1343.
- Many swaps in `reopen`: 2 for each mode is few.

## Left behind

No tracked file is changed, and nothing that I started still runs. The worktree is now detached at 24416c1e. My program, its logs and disk images are under the worktree's `target/`, which git ignores. I stopped one queued boot of my own, to put the window tries into it.

## What was done (by the author)


1. Mended: `passwd` gives the list its name back first, as `adm`, and then checks it. The selftest puts a list aside that others can have changed, and `passwd` refuses it.
2. Mended: `newuser` refuses while `none` has a process, if there is no home. The selftest has such a process.
3. Mended in `run_apart`. When the host's owner runs `none` or `login` at a console, that process takes a note group of its own and has the interrupts come to it alone, and it gives the console back to its caller at the end. A script that runs `none` still ends by `^C`, as the caller is sent an interrupt that ended the command. `spike/desktop-check.sh` ends three commands in a shell of `none` in a window, one after the other, and then goes on in the shell of the owner.
4. Mended: one text that is true for all three.
5. Left as it is.
