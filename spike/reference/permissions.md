# What a file server allows: cases for M20-T6

Written on 2026-12-30 for the checks in `lib/fileserver`, before any code. From the manual of Plan 9: `sys/man/5` 0intro, open, remove, stat and walk, and `sys/man/6/users`. The design is in `users.md`, section 7.
The tests of T6 are made from this sheet, and the code after them. Where the manual leaves something open the line says what r9 does. Reviewed on 2026-12-30, `reviews/M20-T6.md`, and corrected after that.

The code is in `lib/fileserver`, the tests in `lib/fileserver/tests/access.rs` (T6). "Today" is what was before that.

Where permission is missing the answer is `permission denied`, before any other reason that would tell what is there.

"Today" is r9 at 947f7a0, by reading `lib/fileserver`, `lib/diskfs` and `lib/memfs`. **No server checks a permission today**: whatever must be refused below for want of one is allowed. The column names only what differs besides that.

## 1. Who is who

The cases use this `/adm/users`:

```
adm:adm:adm:
ann:ann:ann:
bob:bob:bob:
cat:cat:cat:
dan:dan:dan:
dev:dev:cat:bob,ann
all:all::bob,dan
top:top:cat:cat,ann
eve:eve:eve:
```

- `ann` owns the files, `bob` is in `dev`, `cat` leads `dev`, `dan` is in neither. `all` has no leader, so each member leads it: `bob` and `dan`. `cat` leads `top` too, and is one of its members; `ann` is a member and doesn't lead it. `eve` is in no group but their own.
- The user of a request is that of the attach its fid comes from.
- `none` is never an owner, a member or a leader, whatever the file or `/adm/users` says. That is r9's rule.
- A name that isn't in `/adm/users` is a user who is in no group but the one of their own name.
- **A leader who isn't among the members hasn't the group's rights**: the manual calls only those members. So `cat` may change the mode of a file of `dev`, and not its content. Who wants both lists the leader.
- A user is in the group of their own name, also if its line doesn't say so, and leads it only if the line has them as its leader, or has neither a leader nor members. So a user called `dev` would be in `dev`, and not lead it.

| # | Case | Result |
|---|---|---|
| U1 | `ann` and `bob` attach on one connection, `bob` last | each fid, and each walked from it, keeps its own user |
| U2 | attach as `zed`, who isn't in `/adm/users` | allowed, with others' bits only |
| U3 | attach with an empty name, or one over 27 bytes | refused |
| U4 | more different users in a session than the server has room for, 64 | the next is refused, until a new version |
| U5 | `/adm/users` is read again, and `bob` is no longer in `dev` | the next request on a fid that isn't open goes by the new list. Open fids go on (A1) |
| U6 | attach as `dev` | in the group `dev`, and not its leader |

## 2. Which bits count

Whoever asks is allowed if **any** of their sets of bits allows it. Read, write and execute go alike; the table is for one of them. `ann`'s file has the group `dev`.

| # | Bit set for | ann (owner) | bob (group) | cat (leads) | dan | none |
|---|---|---|---|---|---|---|
| B1 | nobody (000) | no | no | no | no | no |
| B2 | owner (700) | yes | no | no | no | no |
| B3 | group (070) | yes | yes | no | no | no |
| B4 | others (007) | yes | yes | yes | yes | yes |
| B5 | owner and group (770) | yes | yes | no | no | no |
| B6 | owner and others (707) | yes | yes | yes | yes | yes |
| B7 | group and others (077) | yes | yes | yes | yes | yes |

- B3 holds for an owner who isn't in the group too: `0intro` says that the owner's request looks at all three.
- B6 is where Unix differs: there a member of the group is refused.
- B8: a file whose owner is `none`, with mode 700: nobody. With 770 and the group `dev`: `bob` and `ann`, who is let in as a member and not as an owner.
- B9: `eve`'s file with the group `dev`, 070: `eve` is allowed, though not in `dev`.
- B10: `ann`'s file with the group `none`, 070: `ann` is allowed; `bob` and `none` are not.
- B11: `ann`'s file with the group `top`, 070: `cat` is allowed, as a member; `bob` is not.
- B12, how each bit is asked: for a file by an open to read, to write and to execute; for a directory by an open to read, a create and a walk.

## 3. Walk

`x` is execute permission, `w` write, `r` read.

| # | Request | Needs | Else |
|---|---|---|---|
| W1 | a walk with no names | nothing | |
| W2 | one name | `x` in the directory of the fid | error |
| W3 | several names | `x` in each directory that a name is looked up in | as W4, W5 |
| W4 | the first name can't be walked | | error; both fids stay as they were |
| W5 | a later one can't | | the qids up to there, no error; both fids stay |
| W6 | `..` | `x` in the directory that is left, not in the one above | error |
| W7 | `..` in the root | nothing | gives the root, with one qid, as the manual says. A name after it needs `x` in the root |
| W8 | a name that isn't there, without `x` | | `permission denied`, not `file does not exist` |
| W9 | a name from a fid that is a plain file with `x` | | `not a directory` |
| W10 | `/a` 711 and `/a/b` 700, both `ann`'s: `bob` walks to `b`, and then `..` | | the first is allowed, the second refused |
| W11 | `bob` is at `/a/b`, 711; `ann` makes `/a` 700; `bob` walks `..` | | allowed, as `x` counts in `b`. A second `..` is refused |
| W12 | `.` or an empty name | | as a name that isn't there |
| W13 | from a fid whose file was removed | | refused. The fid can be clunked |

- W8 is r9's choice, as the other answer tells what is in the directory. With `w` and no `x` a create still tells that a name is there (C1, C8).
- A file at the end of a path needs nothing by itself. A directory that can be walked and not read (711) shows nothing, and gives what one knows the name of.
- W6 is seen by raw clients only: r9's kernel goes by the text of a path and never sends `..`.

## 4. Open

| # | Mode | Needs on the file | Notes |
|---|---|---|---|
| O1 | read | `r` | |
| O2 | write | `w` | |
| O3 | read and write | `r` and `w` | the two may come from different sets: with 042 `bob` reads as one of the group and writes as one of the others |
| O4 | execute | `x` | without `r`; then reads are allowed |
| O5 | any with truncate | `w` besides | also with read alone |
| O6 | truncate, append-only file | `w` | opened and not emptied |
| O7 | remove on close | `w` in the file's directory besides | checked at the open, not at the clunk |
| O8 | a directory, to read | `r` | |
| O9 | a directory, to write, truncate or remove on close | refused for all | |
| O10 | a directory, to execute | refused for all | as today; nothing needs it |
| O11 | an exclusive file that a fid has open | refused for all | by whatever user or attach. After the clunk it can be opened |
| O13 | read and write, 042, by `dan` | refused | `dan` has only `w` |
| O14 | execute with truncate | `x` and `w` | |
| O15 | read with truncate | `r` and `w` | the fid can't write afterwards |
| O16 | an exclusive file that is taken, by somebody without the right | refused | `permission denied`, not that it is taken |
| O17 | an exclusive file that is open: walk, stat, remove, wstat | as for any other file | |
| O18 | the exclusive bit is set while two fids have the file open | both go on | no new open until both are gone |

After the open:

- A1: reads and writes ask only how the fid was opened. The mode, the owner or `/adm/users` may change; the fid goes on.
- A2: a file opened with remove on close goes at the clunk, though its directory can no longer be written.
- A3: a fid that is open can't be walked or opened again.
- A4: an open that is refused changes nothing: the file isn't emptied, and an exclusive one isn't taken.
- A5: a walk with no names from an open fid, and a create on it, are refused.
- A6: a file opened with remove on close is renamed, and another made under the old name: the clunk removes the first one.
- A7: a new version and the end of the connection clunk every fid, so files opened with remove on close go.

## 5. Create

| # | Case | Result |
|---|---|---|
| C1 | `w` in the directory | allowed. `w` alone is enough: a directory with `w` and no `x` takes a create |
| C2 | without it | refused, nothing made |
| C3 | the owner | the user of the fid; also `none`, whose file then has no owner in effect |
| C4 | the group | the directory's, also if the user isn't in it |
| C5 | the mode of a file | what is asked for, without those of the six `rw` bits that the directory lacks. `x` bits stay |
| C6 | the mode of a directory | what is asked for, without those of the nine bits that the directory above lacks |
| C7 | the mode of the open | not checked against the new file's: a file made with 0 or 444 can be written by this fid |
| C8 | the name is there already | refused. The kernel has looked for the name before, and opened it with truncate if it was there, so O5 decides |
| C9 | `.` and `..` | refused |
| C10 | bits for append, exclusive or temporary | allowed to everybody who may create |
| C11 | the name is there, and no `w` | `permission denied`, not that it exists |
| C12 | 777 asked for in a directory of 750 | a file gets 751, a directory 750 |
| C13 | a directory, opened with anything but read | refused, nothing made |
| C14 | an empty name, one with `/` or a control character | refused. The same for a rename, and `.` and `..` there |
| C15 | mode bits that aren't defined: 01000 to 07000, bits 27 and 28 | refused, also in a wstat |
| C16 | refused for any reason | the fid still stands for the directory and isn't open |
| C17 | with the exclusive bit | this fid has it; another open is refused |
| C18 | a create in a plain file | `not a directory` |

C1 and C2 name the directory of S20 to S28, 755 and `ann`'s: `ann` may, the others not. With 775 and the group `dev` `bob` may too, and `cat` not. The same two are for R1 and R2.

C3 to C10 are so in `diskfs`, and since T8 in `ramfs`, but for C10, whose bits it refuses.

## 6. Remove

| # | Case | Result |
|---|---|---|
| R1 | `w` in the directory the file is in | allowed, whoever owns the file and whatever its mode |
| R2 | without it | refused, also for the file's owner |
| R3 | refused | the fid is gone all the same |
| R4 | a directory with something in it, and the root | refused for all |
| R5 | a file that others have open | removed. Their fids go on until the last clunk; that is r9's choice, which the manual leaves to the server |
| R6 | on a fid opened with remove on close, whose directory lost `w` since | allowed by the right it had at the open; the file is gone |
| R7 | a directory with something in it, without `w` above | `permission denied`, not that it isn't empty |
| R8 | on an open fid, whose directory lost `w` since | refused, and the fid is gone. Only remove on close has its right from the open. That is r9's choice: `remove(5)` asks for `w`, and `open(5)` says that an open file stays removable |
| R9 | a file that is removed already | an error, and the fid is gone |

So in a directory that several users may write, such as `/tmp`, each can remove or rename the others' files. Plan 9 has no bit against that. A `/tmp` for each user is the answer there.

## 7. Stat and wstat

A stat needs nothing on the file. To get a fid one needs W2.

| # | Change | Who |
|---|---|---|
| S1 | name | who has `w` in the directory. The file's own mode and owner don't count |
| S2 | name, to one that is there | refused for all |
| S3 | length | who has `w` on the file. **Of an append-only file nobody**, but to the length it has, with `-a` too. **Today everybody.** The owner or a leader can take that bit off first, in a request of its own |
| S4 | length of a directory | only to 0, which changes nothing. Today every length is refused |
| S5 | mode, mtime | the owner, or a leader of the file's group |
| S6 | the directory bit | nobody |
| S7 | group | the owner, if in the new group |
| S8 | group | a leader of the present group who leads the new one too |
| S9 | owner | nobody. **Before T7 everybody** with `diskfs` |
| S10 | the last changer (`muid`) | nobody. **Today everybody** with `diskfs` |
| S11 | atime, qid | nobody |
| S14 | type, dev | not looked at, whatever they are: the kernel puts its own there. A request with only these is granted and changes nothing |
| S12 | several at once | each has to be allowed, by the state before the request. If one isn't, nothing changes |
| S13 | nothing at all | everybody: what was written is made safe on the disk |

With `ann`'s file of mode 660, group `dev`, in a directory of `ann`'s with 755:

| # | Request | ann | bob | cat | dan |
|---|---|---|---|---|---|
| S20 | length 0 | yes | yes | no | no |
| S21 | mode 600 | yes | no | yes | no |
| S22 | mtime | yes | no | yes | no |
| S23 | another name | yes | no | no | no |
| S24 | group `ann` | yes | no | no | no |
| S25 | group `all` | no | no | no | no |
| S26 | group `all`, the file's group being `all` already | granted to all, and nothing changes: not `muid`, mtime or version | | | |
| S27 | mode 600 and length 0 | yes | no | no | no |
| S28 | mode 600 and another name | yes | no | no | no |
| S34 | group `top` | yes, as a member | no | yes, leading both | no |
| S36 | mode 640 and group `top` | yes | no | yes | no |
| S37 | length 0 and mtime | yes | no, and the length stays | no | no |
| S41 | mode 600 and a name that is there | no, and the mode stays | no | no | no |
| S42 | name, to one that is there | no, as it exists | `permission denied` | `permission denied` | `permission denied` |

- S25: `bob` leads `all` and is in `dev`, but doesn't lead `dev`. `ann` owns the file and isn't in `all`.
- S35: `ann`'s file with the group `all`, to the group `dev`: `ann` may; `cat` not, who leads only the new one; `bob` not.
- S29: with the group `all` on the file, `bob` may change the mode, as a member of a group without a leader.
- S30: a value equal to the present one is no change and needs nothing. With a new length a given mtime or `muid` is a change in any case, as the length sets both. So with the checks on, a whole stat with only the length changed is refused, as nobody may set the `muid`. With the checks off a given `muid` counts with a new mtime too. With them on, an equal one is passed over there, so that an owner can send back a whole stat with a new mtime. The length of a directory is 0 here, as in its stat. That holds for owner, `muid` and qid too, so a stat that is sent back whole works. Today it is refused, as the kernel's type and number are in it (S14).
- S31: a group that isn't in `/adm/users` is refused, but for one's own name.
- S32: on a file that was removed while open, length, mode and mtime go on as before; the name is refused.
- S33: a wstat works on a fid that isn't open, and its rights don't come from the open: a fid open to write whose file has lost `w` can write and can't set the length by a wstat.
- S38: `ann`'s file of mode 000, to mode 600 and length 0: refused, by the state before, and both stay. S39: one of 600, to 000 and length 0: allowed.
- S40: an append-only file with 666: length 0 is refused for all. Its present length is granted to all.
- S43: the root's name: refused for all, but `/` is no change.
- S44: a file of `none` with 666: `none` may set the length, and not mode, mtime or group.
- S45: the bits for append, exclusive and temporary go as the mode, S5.

By `stat(5)` the `muid` follows the mtime:

| # | Case | `muid` |
|---|---|---|
| M1 | `bob` writes to, empties or lengthens `ann`'s file | `bob` |
| M2 | `cat` changes only the mode or the group | stays. `diskfs` sets it today |
| M3 | `cat` sets the mtime | `cat` |
| M4 | a create, a remove or a rename in a directory | the directory's becomes that user |
| M5 | a write of no bytes, or a wstat of equal values | stays |

## 8. With the checks off

`diskfs -a` allows whatever the permissions refuse, and S9 and S10 besides, so that files can be given to a user. `none` may then do all that others may. A user or group that isn't in `/adm/users` may be given too, as a card may have no such file yet.
What is refused for all stays refused: O9, O10, O11, C8, C9, C13 to C15, C18, R4, S2, S4, S6, S11, the length of an append-only file (S3), the root's name (S43), what is refused for a fid (W9, W12, W13, A3, A5, R9) or a user name (U3, U4), and names that are no names.

## 9. What this changes for our programs

- `tar x` sets mode and mtime, then group and owner by a wstat each, and passes over a refusal of the last two. The owner will be refused and the group goes by S7, so it works as it is.
- A program that replaces a file whole (decision 90) makes a new file and renames it. It needs `w` in the directory, and **the new file belongs to who wrote it**. Mode and group must be put back by a wstat, which S5 and S7
  allow to them as the owner, if they are in the group. If not, or if the directory can't be written, the file has to be written in place.
- `init` and `diskfs` make files in the name of a user from the start: the host's owner, not `none`.

## 10. Differences today that aren't permissions

- In `/adm/users` the first two fields, id and name, are the same everywhere here. r9 goes by the name and doesn't look at the number (decision 89).
- `stat(5)` sets the atime of a directory at each attach, walk and create. We set it only when the file was read, so that a walk writes nothing to the card. That should stay.
- A server has one connection, so the exclusive use of O11 is by all its clients, as the manual wants.
