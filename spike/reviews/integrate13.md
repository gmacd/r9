# Review of the joined tree of integrate13

Verdict: can be merged. The join itself breaks nothing that I found, and no user could look into, stop or kill a process of another by the new messages and files. The findings are older than the join or follow from one branch alone. Mend findings 1 to 4 before T9, as `login` and `none` will meet them all.

"Tried" means with a program of my own (`jt`) in QEMU `virt`, 4 CPUs, two boots of 34e89bf4 without windows and two with.

## Findings

**1. Medium. A program that changes its user under the owner's `db` runs free at that moment, and dies at the next breakpoint. (tried; older than the join)**
- `forget` in `port/src/proc/stop.rs` ends the wait of everybody, also of the host's owner, who may still control the process. The process then runs on with the breakpoints in its text and nobody waiting. `db` asks for a stop only once it has woken up.
- Case: `db` as the owner, a breakpoint a few instructions after the write to `/dev/user`, `cont`. The program died in 20 of 20 rounds for `ann` and 20 of 20 for `none`: `broken breakpoint: jt_after+0x0`, then `it crashed, and can't go on`.
- `step` over that write doesn't stop after it. The program was next seen asleep in a later call.
- With an `exec` right after the change, `cont` says only `stop: _start+0x0`, in the next program. Nothing says that the user changed.
- `ratrace` ends there with `permission denied`.
- Mend: when the one who waits may control the process after the change too, keep the wait, the step, the trace and the hold. Or have `forget` leave a stop to come if the waiter is the host's owner's. It must stop before the next instruction in user mode.

**2. Medium. `db program` run by `none` leaves a stopped process that `none` can't end. (tried; older than the join)**
- `start` in `user/db/src/main.rs` puts the child in a new note group. `none` may control only processes of its own note group. So `waitstop` is refused, and the `kill` that `db` then sends is refused too. The child has set `hang` for itself and stops after its exec for ever.
- Seen: `db: 11914: permission denied`, and the child `Stopped`. Only the host's owner can end it. Each try costs a place in the process table.
- Mend: for `none`, don't make a new note group. Or have the child wait on a pipe before it sets `hang`, until the parent has opened its `ctl`, and end if the parent couldn't.

**3. Low to medium. A user can leave a process of `none` stopped, by a race. (tried)**
- `File::write` in `port/src/devproc.rs` checks the user in one hold of the table's lock. `stop` acts in another. If the process becomes `none` between them, `ann`'s stop still counts.
- 3 of the first 23 rounds left a process `Stopped of none`. `ann`'s `start` was then refused. Only the host's owner can start or end it.
- It reaches only processes that were `ann`'s a moment before. The owner's can't be hit so, as `ann` fails the first check.
- `stopall`, `startall` and `startstopall` are right by reading: `slot_for_all` checks in the hold that acts. `stop`, `waitstop`, `start`, `startstop`, `step`, `startsyscall`, `hang`, `nohang`, `kill`, `note` and the writes of registers have the gap (read).
- `device-files.md`, line 122, knows the gap and says that the process "can only lose rights so". It doesn't say that a stop stays.
- Mend: ask `may_control` in the hold that acts, for the messages for one process as for those for all.

**4. Low to medium. `quit` doesn't quit when the process is another user's. (tried)**
- `ann`'s `db`, whose program had become `none`: `cont`, `threads`, `quit` and `regs` each gave `permission denied`, one after another. Only the end of the input or a hangup ends `db`.
- 43312b3e mended `at_end` and `hang_up`, and not the command `quit`.
- Mend: treat `quit` as `at_end` does. Better, say once that the process is another user's now, and end.

**5. Low. Breakpoints stay in such a program, without a word. (tried)**
- After case 4 the program, now `none`'s, died at `ann`'s breakpoint. It was kept as `11874 jt none`.
- The kernel can't mend that well, since `ann` may not write there any more. `db` should say it, and db(1) too.

**6. Low. A program that `db` or `ratrace` starts can't change its user. (tried)**
- They fork without `RFNAMEG` and `RFENVG`, so the child shares both groups with them. The write to `/dev/user` gives `files, name space, environment or memory are shared`.
- It works only if the program takes groups of its own first, or with `db pid`. Neither page says so. `login` under `db` will meet it.
- Mend: the two flags in `start` of `db`, and in `ratrace`. Or a line under BUGS.

**7. Low. `none` with threads in two note groups. (tried)**
- `members` and `stopall` give `permission denied`, and `db pid` can do nothing. `stop` and `start` of the one in the same group work.
- `kill` of that one ends the other as well. That is right, as one memory ends together.
- `next` in `db` takes this refusal for "none is left", and its comment says that such a process "had the memory for itself". That isn't so here. If a thread takes a new group during a `cont`, `db` would end at the end of its input with breakpoints in place (read).

**8. Low, for T9. `^C` doesn't reach a program that became another user inside a shell in a window. (tried)**
- The change gives it a new note group, and the shell has named itself to `consctl`. I ran `ann`'s `db` that way. The first `^C` did nothing to `db`. The second gave the shell's prompt back, while `db` and its program went on.
- `none` and `login` must write `notegroup` with their own number after the change.

**9. Texts.** See the end.

## Commit 4380eff7 (kernel, `forget` ends the hold)

Verdict: **right.**
- **Locks:** it changes one more field in a hold that was there before. `tell` and the wake-up in it are as before. No new lock, no new order.
- **A `stopall` under way:** the process is alone in its memory, or the change is refused. So the wait is for it alone, and ends with `permission denied`. No other member can be left waiting.
- **Members that are still held:** there can be none. A stopped, held or kept member counts, and the change is refused (tried: running, stopped, all held with only one started). One that has left lost its hold in `leave_others`, and `is_any_held` doesn't count it.
- After the change a new thread runs and isn't stopped (tried). The owner can use `stopall` and `startall` on it (tried).
- **Tests:** the host test sets the hold and looks for it, so it fails without the mend. It has a wait for one, and not a wait for all. The change in `threads.rs` makes the older check sure to have its case.
- Finding 1 is about `forget` as a whole and is older than this commit.

## Commit 43312b3e (`db` ends; `kill` beside others)

Verdict: **the `kill` is right; the end is only half done.** See finding 4, and the comment in finding 7.
- **Changes its user, then ends:** the open `members` is empty, the new open gives `process does not exist`, and `db` ends. Right (read).
- **Changes its user, then execs:** the same way gives `permission denied` for `ann`, and `db` ends at the end of its input. The owner follows it into the new program. Right (read).
- **Ends between a failed stop and the `kill`:** `find` fails with `process does not exist`, and `db` ends. Right (read).
- **The current thread leaves in between:** no `kill` is sent, and another thread is told. Right, and a host test has it.
- **`kill` while another waits:** it goes to the current thread and ends all. Right (read; the self-test has it).
- **Tests:** `check_another_user` covers only the end of the input. `quit` and a hangup have no test. The process there only sleeps, so no breakpoint is in it.

## The questions

**1. Who may do what.**
- I tried 9 files (`ctl`, `mem`, `regs`, `fpregs`, `fd`, `members`, `segment`, `noteid`, `syscall`) and 11 messages.
- The owner's open files handed to `ann` and to `none`: all refused.
- `ann`'s files, opened before her process became `none`: all refused, before and after its next exec. One exception does no harm: after the exec, a read of the old `members` succeeds, as that memory has nobody left. By the code it is empty.
- Opened after the change: none opens.
- **One that has left:** `process does not exist` for all. By reading, `ann` could read the memory by `/proc/N/mem` of a member that has left and sleeps while it closes files, though the other is `none` by then. I tried to hold one there with a stopped file server and couldn't, as a clunk doesn't wait. So it is a very short moment.
- **Kept for ever:** only by findings 2 and 3. A user can make the owner's `stopall` fail with `in use`, by waiting for their own process. The owner's `kill` still works (read).

**2. A change under a debugger.**
- Waiters are always woken: `waitstop`, `startstop`, `startstopall`, `startsyscall` and `step` each came back with `permission denied`, and the process ran on (tried).
- No stop is left behind, but for finding 3. Breakpoints are left: findings 1 and 5.
- A child of one that hangs became `none`, ran another program and ended well (tried).

**3. The count of members.**
- It fits. Running, stopped and held members refuse the change. One that has left allows it (all tried). Kept is read only: a fault marks all others to die, so the refusal then matters to nobody.
- A user can't hold up another's change, as only processes of the same program count. A debugger of the same user, or the owner, can hold it up by keeping a thread stopped, which is right.
- None slips through to one that can run or be written. A write needs a stopped process, and one that has left never is.

**4. The new column.**
- Only `wsys` and the self-test read `/proc/N/fd` by columns. Both are right. I searched `user/`, `lib/`, `port/`, `spike/*.sh`, `xtask` and the scripts in `user/archive`.
- No false number: newline, CR, tab, vertical tab, form feed and 0x1c are refused in files, `/env`, `/srv` and binds (tried). U+0085 and U+2028 are allowed and split no line in the parser of `wsys`. The number stands before the name.

**5. `db` on others' programs.**
- The owner on `ann`'s program with two threads: `threads`, `break`, `cont`, `step`, `stack` and `quit` all work, and it goes on after (tried). `ann` on the owner's: refused.
- Programs in `/tmp` with 755, 711 and 700 work with names. 644 gives `permission denied`, clearly said. `ann` can debug by the owner's `/tmp`, and in a `ramfs` of her own (all tried).
- I found no place in `db`'s tests, pages or scripts that forgets the execute bit. The self-test uses `write_program` or `chmod +x`.

**6. `^C` (tried in windows).**
- `db` in the window: `^C` stops the program, and `db` goes on.
- A program in the window that was stopped from outside: the note waits, and ends it after `startall`. The shell stays.
- `db` outside, program in the window: `db` says `note interrupt`, and the next `cont` delivers it.
- An owner's `db` whose program became `ann`'s: `^C` reaches `db`.
- Deleting the window ended `db` each time, and nothing was left stopped.
- The exception is finding 8.

## Pages and sheets
- **proc(3):** "Its user and the host's owner may use all files" isn't true after a change of user, until the next exec. Nor is it for `none` outside its note group. The page also doesn't say that a change of user ends a wait with `permission denied`, and takes back stops but no breakpoints.
- **db(1):** nothing about a change of user. See findings 4 to 6.
- **`device-files.md`, section 3:** `members` is missing. It is 440, checked at each read for all members. Line 122: see finding 3.
- **`users.md` 7.3:** the list of private files lacks `members`.
- **`debugging-threads.md`:** nothing about a change of user ending the hold.
- True as far as I looked: decision 102, wsys(4), window(1), ramfs(4), and proc(3) on `fd`, `members` and the three messages.

## Not checked
- The gate, `cargo xtask test`, clippy, the format, the boot checks, `desktop-check`, and the builds for x86-64 and riscv64. I built only aarch64.
- raspi4b and real hardware.
- A kept member beside a change of user, in a booted kernel.
- The race of finding 3 with `stopall`: my test ended early by a fault of its own, so that is by reading. The other messages of finding 3 are by reading too.
- `db` as `none` on a program that changes its groups while it runs.

## What of mine is left
In the worktree `m20-reader/joint`, nothing committed:
- `user/jt` (the test program), and one entry for it in `user/Cargo.toml` and `user/Cargo.lock`;
- scripts and logs in `target/scratch`: `plain.log`, `plain2.log`, `windows.log`, `windows2.log`;
- builds in `target` and `user/target`, 1.5 GB.

No process of mine runs. All of it can be deleted.

## What was done (by the author)


None of the findings comes from the join, and none lets a user reach a process of another. They are in S-127, to be mended before M20-T9 is merged, as the verdict asks. The pages and sheets named above are mended with them.
