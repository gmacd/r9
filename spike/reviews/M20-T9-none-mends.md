# Review of the mends of none and the passwords of M20-T9

Verdict: can be merged after finding 1. The hole of `fwstat` is closed, and I found no other way to it. An early `^C` still gets lost, and its mend is small. Finding 2 should be fixed or put on the page.

I read commit 86471e7f. "Tried" means on QEMU virt with my own copy of that commit. The worktree has uncommitted changes that aren't mine (`user/Cargo.*`, `newfile.rs`, the page of `chmod`, the selftest). I didn't review them.

## Findings

**1. Should be fixed before the merge, tried. An interrupt while `none` starts is lost, and the shell gets it twice.**
- A small "shell" ran `none sleep 4321` in its own note group, and one interrupt went to that group after a set time:

| after | shell got | command |
|---|---|---|
| 3, 6, 8, 10 ms | 1 | not run |
| 12, 15 ms | **2** | **goes on** |
| 20 ms | 1 | **goes on** |
| 30 ms and later (4 tries) | 1 | ended |

- *Lost:* the child inherits `pass_on` by the fork. There `COMMAND` is 0, so the handler sets the child's own `IS_EARLY`, says that the note is dealt with, and nobody looks at that again. This lasts until the exec, so also while the lines are done and `ramfs` starts. By reading, a `mount` that is interrupted there also counts as a line that failed, and the command runs with less in its name space.
- *Twice:* until the child writes `/dev/user` it is in the caller's group. So `notepg` of its pid sends the note to the shell again. `rc` waits no longer at a second interrupt.
- *Mend:* fork with `RFNOTEG` too, and call `libr9::notify(None)` first in the child, as `rc` does before an exec. The child must also end if its copy of `IS_EARLY` is set. Then the parent alone passes the note on, and it ends the child.
- The selftest can't see this, as it waits until the command runs.

**2. Should be fixed or said, tried. When `none` itself is killed, the command goes on.**
- `none sleep 77 &`, then `echo kill >/proc/$apid/ctl`: `none` was gone, and `sleep` and its `ramfs` were still there at the end of the run.
- `$apid` and the first pid that one sees are now the parent's, so this is what people will do. A kill can't be caught, so the page should say that the command must be ended too. By reading, any other note that ends `none`, such as `alarm`, does the same.

**3. Note, tried. An untrusted program can have the machine halted by its status.**
- `none rc -c 'exit halt'` at the first shell, then `^D`: `init: halt`, and the machine stopped. `users.md` 7.6 says that `halt` counts only from the owner's shell.
- `none` hands the status on as it is, and `rc` ends with it. It was the same before the mends. `none` could put its own name before a status that isn't empty.

**4. Note, read. The passwords are optimised only in the root workspace.**
- `user/Cargo.toml` is a workspace of its own, with `opt-level = 1` and without the new entries. `login` and `passwd` will be built there.
- Put the entries there with the first program that uses `lib/password`, and before the time is measured on a Pi.

**5. Notes on the texts.**
- The page says "For what isn't trusted at all there is a window". The next paragraph says that `/dev/cons` in a window is the machine's console. So a window doesn't keep the program from what is typed there, nor from its `^C`. I would take the sentence out.
- `login.md` says that nothing is bound over `/boot` in the new name space. That isn't so with a `-n` file that does it. It is harmless, as all of that runs as `none`.
- `device-files.md` 97 still says that `none` claims `^C` for the new group.

## The questions

**1. The kernel's rule**
- My attack is refused in all three parts with the file open to read, to read and write, and to append. The file kept its mode and name.
- Also tried as `none`, with the owner's file as descriptor 0. None of these changed it:
  - `chmod` and `rm` of `/fd/0`, and `chmod` of a file that `/fd/0` was bound on: `unsupported`
  - the descriptor posted in `/srv`: `chmod` of the name is `unsupported`, `fwstat` of what it opens is refused
  - `>/fd/0` on a descriptor open to read: `permission denied`
- `ORCLOSE` through `/fd/0` was refused in the first round. An open through `/fd` or `/srv` gives the same Chan, so the rule holds there too (read).
- What the descriptor was opened for stays allowed: a program given a file to write can overwrite it.
- **Is anybody hit?** I found nobody. Through a descriptor only `touch`, `tar`, `NewFile` (with it `cp`, and what else saves by it) and the rename in `file.rs` change a file, each one that it has just made or opened itself by a path. The shell's `>file` changes nothing that way. It would hit who changes their user but keeps the owner's mounts. `none` doesn't, and `login` isn't to.
- **A new host's owner:** a file of an older mount keeps the old name, but the owner is let through by `is_host_owner`. So it doesn't matter to them (read). A later user with the old owner's name would count as the one who mounted. The server believes that already, by the name in the attach.

**2. `none` as the waiting parent**
- *The handler:* it takes no memory and no lock. The library's `close` flushes the output, but by a try that gives up, and `none` has nothing buffered. The kernel keeps the error text over a handler, so `wait` still sees `interrupted`.
- *A `^C` once the command runs:* `none cat /dev/zero` ended at the first one, with nothing left (tried).
- *A command that ignores it:* `none` waits on, and the shell gives up at the second `^C`, as with any command (read). *Hangup:* passed on in the same way (read).
- *Status:* `exit abc` came through (tried). `interrupted` is in the selftest.
- *With `&`:* `rc` gives it another group, so `^C` doesn't reach it. That is right.
- *`none` in `none`, and `none` run by `ann`:* `^C` doesn't reach the command. After the second one the shell goes on, and the command and the waiting `none` stay (tried). The page says so.
- *A pipeline:* `none cat file | sed 1q` works (tried). The parent keeps its copies of the descriptors, so a command that closes its input early and goes on doesn't end who writes to it. I would leave that.
- *Without a command:* `^C` ends what runs in the inner shell, and afterwards the outer one has it again (tried).
- *Is the parent a danger?* Hardly. A program of `none` was refused `/proc/N/fd` of a process of the owner's (tried on the shell). The parent only waits, and reads nothing of the command but its status, see finding 3.

**3. The root device.** The author is right and my advice was wrong: `ls '#r'` says `unsupported`. What `login.md` says of it is right, but for the point in finding 5.

**4. My findings 3 to 10**

| finding | now |
|---|---|
| 3, 5, 8, 10 | mended. The password tests take 1.4 s |
| 4 | mended, but for the texts in finding 5 |
| 6 | the blocks are wiped. The first hash on the stack is fairly left open |
| 7 | the comments say it. That is fair until `COST` is raised |
| 9 | mended. The flag out of a variable and the file that names itself are fairly left |

`cargo test -p password -p command` passes, and so do the 58 tests of `devmnt` in my copy. The new test there and `check_own_change` test what they say, and neither depends on time.

## Not checked
- The gate, clippy, and the selftest, which I didn't run myself.
- A real disk or `diskfs`, a window, the Pi machines, x86-64 and riscv64.
- A hangup, a command that ignores `^C`, and a real change of the host's owner: only read.

## What was done (by the author)

- 1: mended as proposed. The selftest sends an interrupt after each of 0 to 39 ms, and `none` must end each time with nothing left.
- 2: the page says it.
- 3: `none: ` stands before a status that isn't empty.
- 4: comes with `login`, the first program there that uses the crate.
- 5: the texts are mended.
