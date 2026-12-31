# Review of the connection numbers of M20-T8

Verdict: can be merged after finding 1 is mended. That is a text file, not code. I found no fault in the code that blocks. Findings 2 to 6 are small.

## Findings

**1. `spike/reviews/M20-T8-mends.md`: this isn't a review, and what it says of the code is false. To mend before the merge. (read)**
- Lines 1 to 69 are an agent's compacted session memory: a broken heading, "All user messages", "Pending Tasks", "Current Work", and at line 66 the path of a private transcript under `/home/dev/.claude`. It has no verdict.
- Line 73 says that the number of the server's start is in the upper bits of each file's number. It isn't: `Node::qid` in `lib/winfs/src/server.rs` has only the window and the kind.
- Line 76 says that pieces of `/proc/N/fd` that don't fit together stay possible. This commit ended that.
- Mend: replace it with the real findings and verdict of that round, and what was done in 36fb7ec9.

**2. Decision 102 and `users.md:333` say that the note goes to a process. It goes to a group. (read)**
- "A process that has none open gets no note, also if others of its group have" is true only of the process that is *named*.
- `send_notes` writes to `notepg`, and `post_to_all` in `port/src/proc/note.rs` sends to every member. So a member without a file of the window does get the note, once another member that has one is named.
- That is right for `^C` on a pipeline. The text should say: "The process that is named must have a file of the window open; then its whole group gets the note."

**3. The 8 KiB limit (S-124) can be ended in `wsys`, with no change of the kernel. (reasoned, not tried)**
- The author's reason holds for a line that is spliced from two reads. It doesn't hold for whole lines.
- Read again from the offset of the last newline of the piece before, and give each piece to `has_open` alone. Each read is of one moment. The first "line" of a later piece is then empty, or the rest of a cut line, and `skip(1)` drops it already. All others are whole lines of one moment.
- Writing it down is enough for this merge. A list by connection in the kernel isn't worth it.

**4. S-124 understates the case. (tried with a small host program)**
- It says "about 60 files with names of 70 bytes and more". Long names need far fewer. Files that come before the window's one and hide it:

| Bytes in each name | Files needed |
|---|---|
| 64 | never |
| 70 | 63 |
| 100 | 52 |
| 150 | 39 |
| 255 | 26 |

- "More than about 64 bytes on average" in decision 102 is right.
- An ordinary program is safe, as its window's file is among descriptors 0 to 2, at the head of the list. It needs all three redirected and then many files with long names.

**5. `user/wsys/src/main.rs:280`: if `wsys` can't find its own connection, the sender ends without a word. (read)**
- No window then gets a `^C` or hangup until `wsys` starts again. An error from `open_files` just before does the same.
- I see no way to it but lack of memory: the process has about four descriptors and names have at most 256 bytes. An error status such as "no connection" instead of `Ok(())` would help whoever looks for it.

**6. Selftest, `user/selftest/src/windows.rs`: two notes. (read)**
- If the attack works, the check that fails is usually `ends(last, …)`. Its text is "a window's note doesn't reach another user's program", which points the wrong way. The line printed before it does name the process.
- `forge` takes each read as one message, but a pipe is a byte stream. It works because the kernel sends only version, attach, walk and open there, each after the last reply, and no clunk falls between. If a lookup ever clones the mount's root, it can fail by timing. Reading by `message_len`, as `lib/fileserver` does, would be safe.

## The questions

**1. Can a note still be sent wrongly?** I found no way for a process with no file of the window, but for finding 2.
- *Forged lines:* every name goes through `path::clean` or `check_elem`, and the mount name now through `check_chars`. So no name has a newline or CR. The number stands before the name, so blanks in names do nothing. The current directory's line is skipped. Bytes that aren't UTF-8, U+0085, U+2028 and U+00A0 split nothing (tried).
- *Numbers:* they are 64 bits, count up and are never used again. A new session on the same pipe gets a new one.
- *Descriptors by `/srv` or `/fd`:* these give the same Chan, so the true connection. If the owner's program opens a window's file that somebody posted, it does have that file open and can be named. That is the rule, not a hole.
- *Process numbers* count up too, so none is used again between look and note.
- *Between look and note* the process may close the file, which is harmless. An attacker can't be in the owner's note group: `become_user` makes a new one, and `noteid` can't be written.
- What stays is what decision 102 says: a program with an inherited mount can name any process that uses a window.

**2. Can windows be behind different Sessions?** No.
- `/srv/wsys` gives the same `Arc<Chan>` that `start` mounted, and `Session::on` finds the session by that Chan under the table's lock.
- The reader's open `notes` file keeps the session alive, though `/mnt` is unmounted in `start`.
- Files of an earlier `wsys` have another number, rightly.

**3. Locks and memory.** Right.
- `private()` clones two `Arc`s under the Chan's own lock, with no allocation. The clone drops after it.
- `read_files` holds no lock while it makes lines. A last drop there sends a clunk, which doesn't wait.
- The longest line before the name is 111 bytes by my count, and `DESCRIPTOR_MAX` is 112.

**4. Is one read of one moment?** Yes for the descriptors: `FdGroup::chans` copies all in one hold, and one `pread` of 8192 is one device read. A line cut at the end is dropped. For the limit see findings 3 and 4.

**5. The selftest.**
- It tests the attack: a process of the owner holds a file of `none`'s server with the true number of the window's `cons`, and is then named.
- With only the file's number compared it would fail. `fooled` would end by "hangup" before `last` or `first`, and `wait` gives it first. So `sleep(100)` isn't what the check depends on, and a slow host can't make it fail. There is no fixed margin, only the 20 s patience and long sleeps.

**6. Texts.** `debugging.md`, `bind(1)`, `ramfs(4)` and the doc comments are true and plain. For the others see findings 1, 2 and 4.

## What I ran
- `cargo test -p port -p winfs` in the worktree: all pass.
- In a copy of 36fb7ec9: `xtask dist` for aarch64, `cargo fmt --check`, and clippy for all three architectures, without warnings.
- `boot-check.sh virt-selftest` three times: ok each time. The newest kept log in the worktree (04:58, before the commit) is a failure in this very check, so I wanted to see it pass.

## My cases, and whether the tests have them
I had seen the host tests in the diff before I wrote these down, but not the selftest.

| Case | In the tests |
|---|---|
| Same number, other connection | yes, host and selftest |
| Current directory that looks like a line | yes |
| Name that looks like a line | partly: a name with the number 57 in it |
| Newline in a mount name | yes |
| New session on the same pipe | yes |
| Only the window's directory open | yes |
| Names not UTF-8, or with Unicode blanks | no; I tried them, right |
| All fields at their widest | only the qid; I tried all, right |
| List cut at any byte | no; I tried cuts at 0 to 499, right |
| Window's file beyond 8 KiB | no; only S-124 |
| Group member without a file | no; read |
| Process number used again, file passed by `/srv` | no; read |

## Not checked
- No attack of my own in QEMU; the machine ran only the selftest.
- I didn't see the selftest fail with the comparison taken out. That is judged by reading.
- Not run: the rest of the gate (`desktop-check`, `acme-check`, `halt-check`, raspi4b), and dist for x86-64 and riscv64.

I changed nothing in `/home/dev/code/r9/m20-t8`; the test run wrote only to its `target`. My copy (2.1 GB) and the small program are in `/home/dev/code/r9/m20-reader/t8conn` and `/home/dev/code/r9/m20-reader/t8try`, and can be deleted.

## What was done (by the author)

- 1: the file has the review now. The commit was made again without the other text, and is 3c77a5e8 in place of 36fb7ec9; nothing else in it changed. The script that files reviews takes only what the reader wrote.
- 2: the texts say that the process that is named must have a file of the window open, and that its whole group gets the note.
- 3, 4: `wsys` reads the list in pieces, as the review says, so there is no limit, and S-124 is gone.
- 5: the process ends with an error.
- 6: the text of the check doesn't point at the wrong program, and the small server reads messages by their length.
