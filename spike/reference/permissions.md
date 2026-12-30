# What a file server allows: cases for M20-T6

Written on 2026-12-30 for the checks in `lib/fileserver`, before any code. From the manual of Plan 9: `sys/man/5` 0intro, open, remove, stat and walk, and `sys/man/6/users`. The design is in `users.md`, section 7.
The tests of T6 are made from this sheet, and the code after them. Lines with **open** say what the manual leaves open, and what is proposed.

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
```

- `ann` owns the files, `bob` is in `dev`, `cat` leads `dev`, `dan` is in neither. `all` has no leader, so each member leads it: `bob` and `dan`.
- The user of a request is that of the attach its fid comes from.
- `none` is never an owner, a member or a leader, whatever the file or `/adm/users` says. That is r9's rule.
- A name that isn't in `/adm/users` is a user who is in no group but the one of their own name.
- **open**: does a leader who isn't among the members have the group's rights? Proposed: yes. So `cat` counts as in `dev`.
- **open**: is a user in the group of their own name, if its line doesn't say so? Proposed: yes, and leads it only if the line names them or no other.

## 2. Which bits count

Whoever asks is allowed if **any** of their sets of bits allows it. Read, write and execute go alike; the table is for one of them. `ann`'s file has the group `dev`.

| # | Bit set for | ann (owner) | bob, cat (group) | dan | none |
|---|---|---|---|---|---|
| B1 | nobody (000) | no | no | no | no |
| B2 | owner (700) | yes | no | no | no |
| B3 | group (070) | yes | yes | no | no |
| B4 | others (007) | yes | yes | yes | yes |
| B5 | owner and group (770) | yes | yes | no | no |
| B6 | owner and others (707) | yes | yes | yes | yes |
| B7 | group and others (077) | yes | yes | yes | yes |

- B3 holds for an owner who isn't in the group too: `0intro` says that the owner's request looks at all three.
- B6 is where Unix differs: there a member of the group is refused.
- B8: a file whose owner is `none`, with mode 700: nobody. With 770 and the group `dev`: `bob` and `cat`. `ann`'s rights as owner end with the owner.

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
| W7 | `..` in the root | `x` in the root | error |
| W8 | a name that isn't there, without `x` | | `permission denied`, not `file does not exist` |

- W8 is r9's choice, as the other answer tells what is in the directory.
- A file at the end of a path needs nothing by itself. A directory that can be walked and not read (711) shows nothing, and gives what one knows the name of.
- W7, **open**: the manual calls it the same as a walk with no names, which needs nothing. Proposed: as W1, so allowed.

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
| O10 | a directory, to execute | **open** | today refused. Proposed: stays so, nothing needs it |
| O11 | an exclusive file that a fid has open | refused for all | by whatever user or attach. After the clunk it can be opened |
| O12 | remove on close of the root | refused for all | today only at the clunk |

After the open:

- A1: reads and writes ask only how the fid was opened. The mode, the owner or `/adm/users` may change; the fid goes on.
- A2: a file opened with remove on close goes at the clunk, though its directory can no longer be written.
- A3: a fid that is open can't be walked or opened again.
- A4: an open that is refused changes nothing: the file isn't emptied, and an exclusive one isn't taken.

## 5. Create

| # | Case | Result |
|---|---|---|
| C1 | `w` in the directory | allowed. `x` isn't asked for again, as the fid is there already |
| C2 | without it | refused, nothing made |
| C3 | the owner | the user of the fid; also `none`, whose file then has no owner in effect |
| C4 | the group | the directory's, also if the user isn't in it |
| C5 | the mode of a file | what is asked for, without those of the six `rw` bits that the directory lacks. `x` bits stay |
| C6 | the mode of a directory | what is asked for, without those of the nine bits that the directory above lacks |
| C7 | the mode of the open | not checked against the new file's: a file made with 0 or 444 can be written by this fid |
| C8 | the name is there already | refused. The kernel then opens it with truncate, so O5 decides |
| C9 | `.` and `..` | refused |
| C10 | bits for append, exclusive or temporary | allowed to everybody who may create |

C3 to C10 are so today; only C1 and C2 are new.

## 6. Remove

| # | Case | Result |
|---|---|---|
| R1 | `w` in the directory the file is in | allowed, whoever owns the file and whatever its mode |
| R2 | without it | refused, also for the file's owner |
| R3 | refused | the fid is gone all the same |
| R4 | a directory with something in it, and the root | refused for all |
| R5 | a file that others have open | removed. Their fids go on until the last clunk; that is r9's choice, which the manual leaves to the server |

So in a directory that several users may write, such as `/tmp`, each can remove or rename the others' files. Plan 9 has no bit against that. A `/tmp` for each user is the answer there.

## 7. Stat and wstat

A stat needs nothing on the file. To get a fid one needs W2.

| # | Change | Who |
|---|---|---|
| S1 | name | who has `w` in the directory. The file's own mode and owner don't count |
| S2 | name, to one that is there | refused for all |
| S3 | length | who has `w` on the file |
| S4 | length of a directory | only to 0, which changes nothing. Today every length is refused |
| S5 | mode, mtime | the owner, or a leader of the file's group |
| S6 | the directory bit | nobody |
| S7 | group | the owner, if in the new group |
| S8 | group | a leader of the present group who leads the new one too |
| S9 | owner | nobody. **Today everybody** with `diskfs`; `ramfs` refuses it |
| S10 | the last changer (`muid`) | nobody. **Today everybody** with `diskfs` |
| S11 | atime, qid, type, dev | nobody |
| S12 | several at once | each has to be allowed, by the state before the request. If one isn't, nothing changes |
| S13 | nothing at all | everybody: what was written is made safe on the disk |

With `ann`'s file of mode 660, group `dev`, in a directory of `ann`'s with 755:

| # | Request | ann | bob | cat | dan |
|---|---|---|---|---|---|
| S20 | length 0 | yes | yes | yes | no |
| S21 | mode 600 | yes | no | yes | no |
| S22 | mtime | yes | no | yes | no |
| S23 | another name | yes | no | no | no |
| S24 | group `ann` | yes | no | no | no |
| S25 | group `all` | no | no | no | no |
| S26 | group `all`, the file's group being `all` already | no change | no change | no change | no change |
| S27 | mode 600 and length 0 | yes | no | yes | no |
| S28 | mode 600 and another name | yes | no | no | no |

- S25 for `bob`: he leads `all` and is in `dev`, but doesn't lead `dev`. For `ann`: she owns the file and isn't in `all`.
- S29: with the group `all` on the file, `bob` may change the mode, as a member of a group without a leader.
- S30: a value equal to the present one is no change and needs nothing. Of owner, `muid`, qid and the like too: a stat that is sent back whole works. **open** in the manual; proposed so. Today a stat with
  type, dev, qid or atime filled in is refused, though they are equal.
- S31: a group that isn't in `/adm/users` is refused, but for one's own name.
- S32: on a file that was removed while open, length, mode and mtime go on as before; the name is refused.
- S33: a wstat works on a fid that isn't open, and its rights don't come from the open: a fid open to write whose file has lost `w` can write and can't set the length by a wstat.

## 8. With the checks off

`diskfs -a` allows whatever the permissions refuse, and S9 and S10 besides, so that files can be given to a user. What is refused for all stays refused: O9, O11, O12, C8, C9, R4, S2, S6 and S11.

## 9. What this changes for our programs

- `tar x` sets mode and mtime, then group and owner by a wstat each, and passes over a refusal of the last two. The owner will be refused and the group goes by S7, so it works as it is.
- A program that replaces a file whole (decision 90) makes a new file and renames it. It needs `w` in the directory, and **the new file belongs to who wrote it**. Mode and group must be put back by a wstat, which S5 and S7
  allow to them as the owner, if they are in the group. If not, or if the directory can't be written, the file has to be written in place.
- `init` and `diskfs` make files in the name of a user from the start: the host's owner, not `none`.

## 10. Differences today that aren't permissions

- `stat(5)` sets `muid` when the mtime changes. `diskfs` sets it at each wstat, of the mode too.
- `stat(5)` sets the atime of a directory at each attach, walk and create. We set it only when the file was read, so that a walk writes nothing to the card. That should stay.
- A server has one connection, so the exclusive use of O11 is by all its clients, as the manual wants.
