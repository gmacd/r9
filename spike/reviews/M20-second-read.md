# Second read of the mends of M20-T2, T3 and T4

**Verdict: the kernel part is ready. Two of our programs still trust or trip over a name that another user made first: `init` at a halt, and `wsys` with its segments.** Both mends are small. I found no way past the kernel's checks, and nothing lost in the merge. Neither fault does harm while every process is the host owner's.

"Tried" is on QEMU virt with 4f470e7 and a small tool of mine that runs a command as `ann` or `none` and makes names. "Read" is from the code only.

## To mend before the merge

**1. `init` opens `/srv/wsys` without looking whose it is.** `user/init/src/waiting.rs:169` and `:219`, plain `File::open`. Tried.
- It matters when the owner's `wsys` doesn't run (`windows=no`, or it was never started) and another user has made the name with mode 666.
- Pipe that nobody answers: `halt` gave up only at its 10 s limit. It said `waits up to 8 s more for init 271`, and nothing about `ann`. A plain halt takes 0.6 s.
- Server that answers with a `groups` file of `ann`'s choice: `init` waited 10.6 s for the owner's `sleep`, which was in no window. So `ann` chooses what a halt waits for.
- Mode 600: no delay (tried with a pipe).
- Read: a false server that also accepts `new` can answer `halt` in the window of `read_window`, which ends the wait early. The window names in `groups` go into `/mnt/{window}/wctl` unchecked, so `..` in them reaches any file called `wctl`.
- Mend: `libr9::open_post` in both places. Name `init` in `device-files.md` sections 4 and 5, which list only `window`, `menu` and `wsys`.

**2. Another user can keep `wsys` from making windows.** `user/wsys/src/main.rs:392` (name `#g/wsys.PID.N`), `:393` (error). Tried.
- The pid is in `ps` and N counts up. `ann` made 55 names `wsys.274.N`. After that `window` and `menu` failed each time, with `no memory for the window`, which is wrong.
- Made before the start with guessed pids, the first window of the desktop doesn't come. The text is only on the console.
- Each try uses up one number, so it ends after as many failures, unless `ann` makes more. The owner can remove the names by hand; windows then work.
- Mend: when the create fails, remove that name and try once more. The pid is `wsys`'s own, so the name can only be a stranger's or a leftover. Also pass on the real error.

## The servers

Unless it says otherwise, I tried as maker both `ann` and `none`.

| Program | Tried | What happened | Is the user told? |
|---|---|---|---|
| `wsys -i`, name made before | silent pipe 666, 600 and 666 for mounts; answering server 600 (666 by `ann` only); name with nothing posted 600, 666 | starts each time and takes the name over | no, it says nothing of the stranger's name |
| `wsys -i`, name made again without end (`ann`) | 3 starts during the loop | all 3 fail | yes: `file already exists`, but not whose |
| `wsys` while it runs | make or remove the name | refused | yes, `permission denied` |
| `wsys` killed | what stays in `/srv` | the name stays and is the owner's. By the modes nobody else can take it (read) | - |
| `wsys` segments (`ann`) | finding 2 | no windows | wrong text |
| `window`, `menu` | all cases of the first row | refused | yes, `posted by another user` |
| `window` run by `ann`, `none` | the owner's `wsys` runs | refused | yes, `permission denied` |
| `winmenu`, `textmenu` | the owner removed `/srv/wsys` while `wsys` ran, then a stranger made it | they mount the stranger's server; with a silent pipe `textmenu` hangs | no |
| `mount` | 666 answering, silent, empty; 600 (`ann`) | mounts it; hangs; `nothing posted`; refused | no for the first two |
| `ramfs -s` | 666 answering, silent, empty; 600 (`ann`) | fails, no harm | yes, `file already exists` or `permission denied`, not whose |
| `diskfs -s` | 666 and 600, silent, answering, empty | fails before it touches the disk | yes, `/srv has a server of that name already` |
| `diskfs`, `ramfs` while they run (`ann`) | remove; mount; for `ramfs` also make | refused | yes |
| `init`'s own post `initdisk` | read only | safe: made and removed before the first shell, never again | - |
| `init` at a halt (`ann`) | finding 1 | late | not of the cause |
| `acme` | ran in a window; read | posts nothing and opens no name in `/srv`; it uses its own pipe | - |
| `doom`, segment `#g/doom.PID` | read only | with the name taken it reports `no keyboard` and goes on without keys | yes, not of the cause |
| profile, `winstart`, `usbd` | read | they only start `wsys` or `window`, or use no names | - |

With `ann` holding all 28 names and 56 segments that a user may have, the owner's `wsys`, a window and `ramfs -s` still worked (tried).

## Other findings, worst first

3. **The selftest's squatted pipe isn't silent.** `user/selftest/src/users.rs`, `post` and `squat`. Read.
   - `_other_end` is dropped when `post` returns, so the pipe is hung up. The old `wsys` already took such a name away (`HUNG_UP`). So the test probably passes without the mend of T4.
   - The mend itself is right: I tried it with a pipe whose other end was held.
   - Mend: hold the other end until `wsys` has started. Add a server that answers with 666, the worst case of the first review.
4. **A `mount` of a silent server needs two `^C`.** Tried. The first does nothing that is seen. The second gives the prompt back, but the process stays asleep until it is killed. A kill and a halt do end it. It may be older than these commits; I didn't compare. Mend: an issue of its own.
5. **`ramfs -s x; mount /srv/x /n` in a script mounts a stranger's server**, as `mount` doesn't look and a script goes on after an error. Tried as single commands. The sheet accepts this for `mount`. Mend: a sentence on the pages of `mount` and `ramfs`, or have `mount` warn when the maker is neither the user nor the host's owner.
6. **`wsys` takes a name away without a word.** Mend: one line on the console with the maker's name.
7. **`winmenu` and `textmenu`** can only be deceived after the owner removes `/srv/wsys` by hand. A flag of `mount` that uses `open_post` would close it. Low.
8. In `cons.rs`, the module's text on `notegroup` has a line far over 100 columns. Read.

## What holds

**Cures of the first reviews** (read, and tests where named)
- T2: 1, 2, 3, 4, 6 and 8 are mended. 5 is left on purpose. 7 is partly done, as the author says.
- T4: 1 is mended for `wsys` but not for `init`. 2 to 6 are mended or in the sheet; 7 and 8 are in the sheet; 9 is left on purpose.
- T3: 1 is mended, with a test through `consctl`. 2 is said to be in T8's row; I didn't look there. 3 to 6 are done as written.

**The merge** (read, both sides compared)
- `is_closed` is set in `become_user`, copied in a fork, cleared in `replace_image`, and reset in both ways to make a first process.
- Kept places are there for processes, names, segments, pipes and sessions. `stop::forget` and `group_to_interrupt` are whole. `crash` still keeps the owner.
- `mem` has both checks: the user at each read and write, then the number of its memory. An exec between the two makes the call fail.
- The look for shared memory in `become_user` compares the counted `Space`. A process that has ended gives its space back before its parent's `wait` returns, so it doesn't get in the way.

**New faults from the mends:** none found.
- `check_remove` asks `perm` first. For files of a server that is always fine, and for a name that is gone it gives the right error.
- `open_post` is safe if the name is removed and made again: the qid is compared after the open.

**Runs on the unchanged sources**
- `dist` for aarch64 builds, and `boot-check.sh virt-selftest` passes.

**Tests**
- `cargo xtask test` ran with my tool in the tree: `port` had 931 passed. It stopped at `lib/man`, as my tool has no page. Without the tool `lib/man` passes. What comes after `lib/man` did not run.

## Not checked

- Clippy, riscv64, x86-64, the Pi, `desktop-check.sh`, `acme-check.sh`.
- Doom on a machine (I found no wad), and `initdisk` with a stranger's name.
- The menus by a real mouse press: I ran the scripts from the console.
- `wsys`'s own files and notes for other users (T8), and races between CPUs, but for the loop on `/srv/wsys`.

## The worktree

`/home/dev/code/r9/m20-reader`, at 4f470e7, nothing committed. Changed: `user/who/` (my tool, new), `user/Cargo.toml`, `user/Cargo.lock` and `xtask/src/main.rs` (to build it). The kernel in its `target` is the one without the tool; run `dist` again to have it. The scripts are `target/scratch/drv.py` and `t1.py` to `t5.py`. No machine of mine is running.

## What was done (by the author)

- 1: `init` opens `/srv/wsys` with `open_post`, in both places, and is named in `device-files.md`.
- 2: `wsys` takes a segment's name away that is there already, and tries once more. The error no longer says that memory is short.
- 3: the selftest holds the other end of the pipe until `wsys` has started. A server that answers with mode 666 isn't in the selftest, as that needs a second start of `wsys`; the reader tried it by hand.
- 4: S-107.
- 5: a sentence on the page of `ramfs`. `mount` serves whom its user names.
- 6: `wsys` says whose name it took away.
- 7: left, as it needs the owner to remove `/srv/wsys` by hand.
- 8: not done here.
