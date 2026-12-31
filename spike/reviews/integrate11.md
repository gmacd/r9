# Review of integrate11 where its branches meet

**Verdict**: 078c95ae can be merged. No blocker.
- M18-T4 with M20-T5 and T7: I found no way for one member to change what another may do between a check and its use.
- S-90 with T7: with `-r` that finishes, no cut I tried gets a wrong list trusted.
- Finding 1 is a real hole, but only with the checks on. `init` still serves with `-a`. Mend it before a disk is served without `-a` (T10).

"Tried" is a host test against the tree's `diskfs` and `fileserver`. "Read" is from the code only. Nothing ran on QEMU or the board.

## Findings, worst first

**1. While `/adm/users` is replaced by the recommended `cp`, the default groups count.** `lib/diskfs/src/fs.rs:323` and `:356`, `user/libr9/src/file.rs:279-280`. Tried.
- A replacement renames `users` to `users.~old`, then the new file to `users`. In between there is no list, the directories are closed and a keeper's, so `new_groups` gives `Groups::default()`. Each user then leads the group of their own name, whatever the list says.
- The case: the list has `1:eve:bob:bob`, so `bob` leads the group `eve`. `bob` has a file of mode 640 and group `eve`.

| When | `eve` sets the mode of `bob`'s file to 666 |
|---|---|
| the list is there | `permission denied` |
| in the gap, nobody mounts | `permission denied` |
| `eve` mounted in the gap, the list is back since | **works** |
| after the next mount by anybody | `permission denied` |

- `eve` can mount in a loop to hit the gap. The new mode stays afterwards.
- The other direction: from a mount in the gap until the next mount, all members in the list lose their groups, for the whole server.
- The same state lasts in two more cases:
  - **A cut in the gap, then a start without `-r`.** The check finds nothing to repair, so it serves with the default groups. 2 of the 11 cuts that needed no repair ended so.
  - **`settle` fails under `-r`.** `user/diskfs/src/main.rs:183` prints the error and serves. With the disk failing at write 1 or 2 of `settle`, `eve` led `eve`. All changes are refused then, so little can be done with it.
- It is finding 7 of `M20-T7-trust.md` again, by the owner's own `cp`. It needs a user whose name is a group that the list gives to somebody else.
- Mend: in `find_groups`, if `/adm` has no `users` but has `users.~old`, don't use the default. While serving, keep the groups that are known. At the start use `Groups::unknown()` and say that `-r` is needed. Test: a look after each step of a replacement.

**2. A process can't change its user while a thread that has ended is still being cleared away.** `port/src/proc/user.rs:181`. Read.
- `become_user` compares `space` itself. `Table::is_alone` (`space.rs`) also skips members with `has_left`; this doesn't.
- An ending member sets `has_left`, then closes its files, which may sleep. It keeps `space` until its CPU has let go of it. Until then the other gets `files, name space, environment or memory are shared`.
- It errs on the safe side. A program that waits for its thread isn't concerned, as the space is gone before the wait returns. One with `RFNOWAIT` is.
- Mend: use `!table.is_alone(idx)` for the memory. `shared-memory.md` 7 says that M20 does that already.
- I wrote a test (`reader_port.rs`), but it never ran: the lock wasn't free in about ten minutes.

**3. The last flush of the server goes around 52f83365.** `user/diskfs/src/main.rs:199`. Read.
- `device_mut().flush()` asks the disk and not `Fs::flush`. After a flush that failed, `Disk::is_changed` is still set, so this one asks again and may succeed. The server then ends with an empty status though a write was lost.
- The request that failed did get its error, so only the status is wrong.
- Mend: have the end go through `Fs`, for example by a wstat that changes nothing, or make `Fs::flush` public.

**4. Who may change a file's mode can have it removed without the right to write the directory.** `lib/diskfs/src/fs.rs`, `settle_dir`. Tried.
- `d` is 755 and the owner's. `d/a.~1.2` is `cat`'s, of the group `eve`, which `bob` leads. `bob` may not remove it. He may set `DMTMP`, and the next `diskfs -r` removed it.
- It needs a file that has such a name already, and a file `a` beside it. A leader could empty most such files anyway.
- Mend: a sentence in `diskfs(4)`. No code.

**5. Texts.** Read.
- `users.md` 7.3 says that the write to `/dev/user` fails while descriptors, name space or environment are shared. Memory is missing. The code and the error have it.
- `newfile.rs:283`: the `SAFETY` comment of `remove_unfinished` rests on "the only thread". Since T4 a member inherits the handler and shares `UNFINISHED`. One could read the path while another frees it. Only the selftest makes threads today. Write the limit into the doc of `NewFile` and of the thread call.

## What holds

**1. Members of a group and the user** (read)

| Case | Who counts | Why nothing comes between |
|---|---|---|
| write to `/dev/user` | the writer | the look at all four groups and the change are one hold of the table. A process that shares any is refused, so members of one memory always have one user |
| a fork meanwhile | the parent, in the hold that makes the child | the child's groups are the parent's, which is in the table with them all along |
| open, create, remove, post, segment | the caller | only a process itself changes its user, and it is in the call |
| mount, attach | the caller at the attach, then the mount's user for good | the name is copied by value. The mount goes to the caller's name space |
| `#p` files | the caller, at each read and write too | the target can change between check and act, but only lose rights (`device-files.md`, T3). `mem` is bound to the number of its space |
| note to a group | the sender | group and right are looked at in the hold that sends |
| `/dev/hostowner` | the writer | one hold, once |

- **Buffers**: a path, a user name, a stat record, an `aname` and the data of a write are copied into the kernel once, before any check. A member that changes them later changes nothing.
- **Descriptors**: a call looks a descriptor up once and keeps the Chan. One that is closed or replaced meanwhile doesn't matter. A post keeps the Chan that it checked and claims that one.
- **Old rights**: a thread can't go on as the old user, as the change is refused while it is there. A thread made after a change inherits `is_closed`. An exec by one member opens only that one.
- **`none`**: two threads of `none` in different note groups can't control each other through `#p`. They share memory, so nothing is lost.

**2. S-90 with T7** (tried, but where it says read)
- I cut a replacement of `/adm/users` after each sector of each write. Then `-r`, that cut after each sector too, and `-r` again. The list before was by `r9`, by `eve` or by `adm`: 150 ends.
  - The list was always the old or the new text, whole, with the `muid` of its own writer.
  - `eve`'s old list came back as hers and was refused. `r9`'s and `adm`'s came back trusted. `eve` never led.
- Taking off the mark and giving a name back don't change owner or `muid`. A removal changes only the directory's `muid`, which the trust doesn't look at (read).
- `eve` over `r9` and `r9` over `eve`, with each flush failing: the text was its writer's or `none`'s, live and after a new mount. All later writes were refused.
- `settle` looks at one directory only, and leaves directories alone. For an ordinary user finding 4 is the only gain I found (read).
- `give` leaves the `muid`, so a list by a stranger stays refused (read). The time of the last access changes no `muid` and no version, so it isn't taken for a new list (read).

**3. The merges**
- Of the 11 merges from 9b6c8f9a on, only 948ea33d has a Rust or shell file that was joined by hand: the list of exports in `libr9/src/lib.rs`. It is right.
- `may_unmark` goes by the process's user, the server by the mount's. Where they differ, a rest stays without its mark or the program falls back. No file is lost (read).

## Not checked

- QEMU, the board, the gate, clippy, riscv64, x86-64, and the tree's own tests.
- The races of part 1 on a machine. They are read only.
- Finding 1 with the real `cp` and `mount`. I made the same requests to the server directly.
- `acme`'s way to save, beyond its use of the mark. Sharing of text between programs of different users.
- `give` cut together with a replacement.

My worktree is removed. It held one added `mod` line and my test, neither committed. None of my processes is left. The cases, scripts and output are in `/home/dev/code/r9/integrate11/target/scratch/review-joined/`: `joined/tests/t.rs`, `out.txt`, `reader_port.rs` (not run), `run.sh`, `port.sh`. The paths in `joined/Cargo.toml` and the scripts point at the removed worktree. `reader_port.rs` goes into `port/src/proc/tests/reader.rs` with `mod reader;` in `tests.rs`.

## What was done (by the author)

- 1: a list that is put aside is no missing one. While serving, the groups that are known stay; at a start the disk isn't served, and the error says that `-r` gives the list back. The same holds when the repair couldn't put it back.
- 2: the memory goes by `is_alone`, with a test.
- 3: the server ends with the flush of `Fs`.
- 4, 5: diskfs(4), `users.md` and `NewFile` say it.
