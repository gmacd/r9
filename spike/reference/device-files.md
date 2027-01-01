# The kernel's files: whose they are, and who may do what

For M20-T2 to T4, written on 2026-12-30 before their code. The design is `users.md` 7.3; where this sheet is more exact, it counts. Read for it: the devices of `port/src` at 153195e. Its review is in `spike/reviews/M20-T1.md`, and this is the sheet corrected by it; the corrections were not reviewed again.

## 1. The rule

- **Who asks** is the user of the process that makes the call, at the call. Where there is no process, at boot, it is the host's owner.
- A user has the bits for others. The file's owner has those of the owner and of the group too. The host's owner has those of the group. What any of them allows is allowed.
- `none` never counts as an owner, also not of a file of its own. There are three exceptions: a file whose owner is "who asks", whom it always is; what the Chan of a create may do (below); and section 3.
- **The host** as an owner is whoever is the host's owner now, and not a name. What the host's owner makes in `#s` and `#g`, and the record of a crash of theirs, is the host's. So it stays theirs when `init` names another owner.
- **What a create gives** can do all that belongs to the making, whoever has it: post the descriptor in `#s`, say the size in `#g`, and take the name away with `ORCLOSE`. So `none` can use what it makes. After that only the host removes it.
- An open to read needs `r`, to write `w`, for both both, to execute `x`. `OTRUNC` needs `w`. `ORCLOSE` needs what a remove needs.
- A create needs `w` in the directory. One of a name that is there is an open with `OTRUNC`, and needs what that needs. In `#s` and `#g` the host's owner takes the place of what another user made (decision 100).
- A remove is for the file's owner and the host. No device has a wstat.
- A walk needs nothing: each directory of a device is `x` for all. A stat needs nothing either. So everybody can see which files, processes and names there are.
- The check is in one place, before the device does anything. The device says who owns a file and what the mode is, and has a default for neither. What it checked before it still checks.
- Reads and writes of an open file aren't checked again, but where the table says so.
- `#M` is left out: there the server decides, by `permissions.md`.
- The error is `permission denied`. A file that is gone, or a descriptor that isn't open, says that instead.

In a stat record the uid and muid are the owner, and the gid is the host's owner.

## 2. The files

"Host" is the host's owner. "Now" is what the record shows today, when nothing is checked.

| File | Owner | Now | Mode | Notes |
|---|---|---|---|---|
| Directories of `#r`, `#c`, `#p`, `#f`, `#i`, `#A`, `#S`, `#u`, `#w`, `#$` | host | 555 | 555 | nothing can be made or removed |
| `#r`: files of `/boot` | host | 555 | 555 | |
| `cons` | host | 666 | 666 | who reads it takes what is typed, as in Plan 9. See section 4 |
| `consctl` | host | 666 | 222 | `notegroup N` only for a process whose `note` the writer may open. Raw mode and `^C` go to whoever asks last. See section 4 |
| `null`, `zero` | host | 666 | 666 | |
| `pid`, `ppid` | host | 666 | 444 | |
| `time` | host | 666 | 644 | |
| `user` | host | 666 | 666 | the write decides by the writer (T1) |
| `hostowner` | host | 666 | 644 | the write decides by the writer (T1) |
| `kmesg` | host | 444 | 444 | added after this sheet: the tail of what the console has printed, read only, as in Plan 9. See `kmesg.md` |
| `#w` `wdctl` | host | 666 | 644 | |
| `#$` `*ctl`, `*raw` | host | 444 | 444 | |
| `#f` `fb` | host | 666, or 0 without a screen | 600 | without a screen the open says so, as today |
| `#f` `fbctl` | host | 666 | 600 | |
| `#i` `mouse`, `kbd` | host | 444 | 400 | what is typed can be a password |
| `#i` `mousein`, `kbdin` | host | 222 | 200 | who writes there types for the user |
| `#A` `audio` | host | 222 | 220 | |
| `#A` `volume` | host | 666 | 660 | |
| `#A` `audiostat` | host | 444 | 444 | |
| `#S` partitions, `ctl` | host | 660, or 440 for a disk that is only read | same | see section 4 |
| `#u` `usb/ctl` | host | 444 | 444 | |
| `#u` `epN.M/ctl`, `data` | host | 660; 600, 400 or 200 | same | |
| `#d` directory, `nctl` | who asks | 555, 400 | same | |
| `#d` `n` | who asks | what the descriptor allows | same | `none` too: it is their own descriptor |
| Pipes | who asks | 600 | same | no walk leads there |
| `#e` directory | who asks | 777 | 700 | a create and a remove need `w`. `none` too |
| `#e` variables | who asks | 666 | 600 | the group of the process. No other user is in it, as a change of user is refused while it is shared |
| `#s` directory | host | 777 | 777 | anybody makes a name. **Only its owner and the host remove one** |
| `#s` names | who made it | what the Chan allows | the create's, without what the Chan doesn't allow | only the owner writes the descriptor, once |
| `#g` directory | host | 555 | 777 | as `#s` |
| `#g` segment | who made it | 555 | 555 | only its owner and the host remove it |
| `#g` `ctl`, `data` | who made it | 666 | the create's | only the owner says the size |

The files of a window are `wsys`'s, and come with T8: there `fb`, `fbmem`, `mouse`, `kbd` and the rest are for the window's user.

## 3. `/proc`

| File | Owner | Now | Mode | Checked again |
|---|---|---|---|---|
| `N/` | the process's user | 555 | 555 | |
| `status`, `args`, `ns` | the process's user | 444 | 444 | no |
| `text` | the process's user | 444 | 440 | no: it is the open file |
| `mem` | the process's user | 666 | 660 | no: it keeps the memory of the open (T3) |
| `regs`, `fpregs` | the process's user | 666 | 660 | yes |
| `ctl` | the process's user | 666 | 660 | yes, and after a wait for a stop |
| `note`, `notepg` | the process's user | 222 | 220 | yes |
| `noteid`, `fd`, `segment`, `syscall` | the process's user | 444 | 440 | yes |
| `members` | the process's user | | 440 | yes, for each process with the memory |
| `broken` | host | 666 | 644 | |
| `crash` | host | 666 | 644 | others see only the records of their own processes, so a record has a user. The write is `clear` |

- "Checked again" is at each read and write: the user who asks then must have the right to open the file then. So an open `ctl` handed to another user is worth nothing to them, and one opened before the process changed its user neither.
- **After a change of user**, all but `status`, `args` and `ns` is the host's alone until the next exec, for the children of a fork too. The memory may still hold a password that `login` was given.
- A change of user also ends a trace and a step, and tells the one who waits for a stop.
- **The exception:** `none` counts as the owner of a process that is `none`'s and in the same note group.
- A kernel process is the host's.
- A note to a group goes to those of it that the sender may send one to. If there are others, that is no error. Neither does one that nobody gets say so: the sender may open the one that it named.
- `kill` prints a line for each process of a name, and those of others then fail.

## 4. What changes for programs

**A second user has no screen.** The screen, the mouse, the keyboard and the sound are the host's, who has all devices (decision 84). `ann` works at the serial console, or in a window that the host's `wsys` serves. So after a login at the board as `ann` these say
`permission denied`: `wsys`, `fbtext`, `fbflip`, `screentest`, `tone`, `diskfs`, `prep`, `usbd`, and outside a window `acme` and `doom`. T9 and T10 see to it that:

- the profile starts `wsys` only for the host's owner, so that no other login begins with an error;
- `menu` finds the size of the screen in the window's `fbctl` and not in `#f/fbctl`;
- the profile's `halt` says that it is the host's owner who halts, as others may send `init` no note.

**As `none`** a program can't end one that it started in a new note group. `db` can't debug and `acme` can't end its commands. That is accepted, and is on `none`'s page.

**At the console** a program run by `none` beside the owner's shell can read what is typed, have the console raw for as long as it lives, and take `^C`. That is accepted for now and is on `none`'s page; a window doesn't help, as `/dev/cons` there is the machine's console after the change of the name space. `none` stays as the parent and passes `^C` on (`login.md`).

**A false server.** Anybody can make `/srv/wsys` before the owner's window system does, and then has the keys of who mounts it. So `libr9` gets a function that opens a posted name only if it belongs to the one who asks or to the host. `window`, `menu`, `wsys` and `init` use it (T4).

**Kept for the host**, beside the list of 7.3: some of the 64 segments. Not kept: the 8 records of crashes and the processes that are kept after a fault, which others can push out.

- Until T9 every process is the host's, and nothing is refused that was allowed, but for a mode that a file doesn't have: a write to `pid` says `permission denied` and not `bad argument`.
- A disk that is only read says `permission denied` when it is opened for writing, as before.
- `test -r`, `-w` and `-x` go by the user: the bits for all, the owner's and those of a group with the user's name.
- `ls -l` shows other modes. The checks at the prompt that have them must change.

## 5. What is done

- T2: the check at open, create and remove, for all of section 2. The code is `check` in `port/src/dev.rs`, tests in `port/src/dev/tests.rs` and the selftest's `users.rs`.
- T4: names in `/srv` and segments of `#g` belong to who made them. For `none` that is the note group too, so two programs that run as `none` don't open each other's. The host's owner may remove all, and opens them as the group does, or by the mode's last bits.
- T4: a Chan is posted once.
- T4: places that only the host's owner can take: 4 of the 32 names in `/srv`, 8 of the 64 segments, 4 of the 32 pipes, 2 of the 16 mounted connections, 6 of the 128 processes. The kernel's own processes count for the host's owner.
- T4: `open_post` of `libr9` opens a server's name only if the host's owner or the user of the process made it, and never one of `none`. `window`, `menu`, `wsys` and `init` at a halt use it, and where another user made the name, the kernel puts what the host's owner makes in its place, for every program (S-109). `wsys` says whose `/srv/wsys` was, if it saw it. `mount` doesn't, as its user names the server. `winmenu` and `textmenu` mount with it, but `wsys` runs them after its own post.
- Kept places are counted from the start of the table. So the owner has these places in all, not as many that are free, and where the owner's own entries fill the first ones a user gets none.
- Who may open a posted name can post its Chan under a name of their own once the first name is gone, and `ns` then says that one. So a name that is open to others, as the disk's will be, must never be removed.
- Names and segments outlive their makers. The end of a login must remove what isn't the host's: T9.
- T3: `/proc` as in section 3. Every file there but `status`, `args`, `ns`, `crash` and `broken` is checked at each read and write as at the open. That holds for `text` and `mem` too. An open `mem` is of the memory of its moment besides, by M18: after an exec it fails.
- T3: `notegroup N` in `consctl` is refused for a process whose `note` the writer may not open, but for the writer itself. The window system's own `consctl` doesn't ask yet: T8.
- T3: `crash` and `broken` are checked at the open only, so `login` must close them: T9.
- T3: nobody looks at the user again after a wait for a stop. A change of user ends the wait with `permission denied`, and one that comes after the process is still tells nothing but that it was.
- T3: between the check of a write and what it does, the process may get another user. It can only lose rights so: from `ann` to `none`, or from the host's owner to one whose memory stays the host's until the next exec. But what was asked still happens: a `stop` that comes so leaves a process of `none` stopped, which only the host's owner can start. `stopall` and its like check in the same moment as they act. S-127 has the mend.

## 6. Attacks to try, by T2 to T4

1. Each file of the table, in each mode, as the host, as `ann` and as `none`: the result is the table's.
2. The same by another way in: `#c/time` and `/dev/time`, a bind of the device elsewhere, `/fd/N` of a descriptor open for less.
3. A create of a name that is there: no way to write a file without `w`. With `ORCLOSE`: no way to remove one.
4. An open file handed to another user by a fork, and one opened before a change of user.
5. A name in `/srv`: removed, written, or made again by another, and between the check and the act.
6. A process that changes its user between the check and the act, and one whose pid is new.
7. `notepg` and `^C` with groups of several users.
8. An owner who isn't called `r9`: what was posted before `init` named them.
9. Many opens of `mem` of processes that have ended.
