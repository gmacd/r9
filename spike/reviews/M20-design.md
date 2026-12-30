# Review of the design for M20 (users), as an attacker

## Verdict

**The base is sound, but section 7 is not ready to build from.** One name per process, no setuid, checks at open, and posts for mounts only: I found no way around these ideas themselves. The holes are in what the sheet leaves out. Four must be closed before code:

1. `none name...` as written keeps the owner's files. It is the only protection offered against one's own programs.
2. Several devices that are open to all today are missing from the list in 7.1. One of them types commands into the owner's shell. I did that in QEMU.
3. The way a login gets the disk back is not designed, and invites a false server.
4. M18 (shared memory) and a change of user are not mentioned together.

Section 10's open point is settled: **a raw attach on a posted name works today, with any user name.** The file it makes belongs to that user on the disk.

"Tried" means in QEMU `virt`, on today's kernel. "Read" means in our code. "Reasoned" means from the sheet and the manual pages only.

## Findings, the worst first

### 1. `none name...` protects nothing as written
- **Attack:**
  1. The owner types `none game`. `rc` forks commands with `RFFDG|RFENVG`, not `RFNAMEG` (`user/rc/src/main.rs:163`). So the game shares the shell's name space.
  2. The disk is mounted there, attached as the owner. The sheet itself says a mount keeps the user who made it. So the game reads and writes the owner's files through it.
  3. It can also `bind` over `/bin` in the owner's own shell.
  4. It keeps the shell's note group and any descriptors it was given.
- 7.6 says "name space from nothing" and "closes all" for `login` only. `none(8)` in Plan 9's `auth` page does build a new name space.
- **Status:** read and reasoned. Would exist after M20.
- **Change:** `none` makes a clean name space, environment and note group, closes all but 0 to 2, sets the directory to `/`, becomes `none`, and only then builds `/lib/namespace`. Say in 7.3 that a bare write of `none` to `/dev/user` drops no mount and no descriptor.

### 2. Devices that type, listen or reset are missing from 7.1
- **Attack, tried:** a program wrote `c` messages to `#i/kbdin`. The owner's shell ran the typed command.
- 7.1 names `/env`, `fb`, `volume`, `mouse` and `kbd`. Also open to all today (listing and code):

| File | Mode | What it gives |
|---|---|---|
| `kbdin`, `mousein` | 222 | keys and clicks for whoever reads |
| `consctl` | 666 | `rawon`; `notegroup N` aims ^C at any process's group (`cons.rs:134`) |
| `time` | 666 | sets the clock (tried) |
| `wdctl` | 666 | `enable` without `restart` resets a board with a watchdog (read, `devwd.rs`) |
| `fbctl`, `audio` | 666, 222 | the screen and sound |
| `/proc/crash`, `/proc/broken` | 666 | clears the owner's records, or sets the limit to 0 |
| `#g` | the default: directories 555, files 666 | see finding 13 |

- **Status:** exists today. It stays after M20 if T2 works from 7.1.
- **Change:** put a table of every file of every device with owner and mode into 7.3. `kbdin`, `mousein`, `kbd`, `mouse`, `fb`, `wdctl` and writing `time` are the host's owner's. `notegroup N` needs the process N to be the writer's user's.
- **Trap:** `#d/n` gives its mode only to the owner (`devdup.rs`, `*0o100`), and pipes are 600. With one owner for all devices, ordinary users could no longer open `/fd/0`. The check needs an owner per file: the caller for `#d`, `#e` and pipes, the maker for `#s` and `#g`, the process's user for `#p`.

### 3. The disk's name in `/srv` at a login
- `init` removes `/srv/initdisk` before it mounts it (`user/init/src/main.rs`, `mount_disk`). But `login` is to mount the disk again as the new user, so a name must stay. The sheet does not say so.
- `post_server` creates names with mode 600 (`user/libr9/src/server.rs`). After T4 no other user could open them.
- **Attack:** the name is missing, because the disk is absent or was removed. An ordinary user posts a server as `/srv/disk`. The next login mounts it as home and runs its profile. The 8 reserved places reserve no names.
- **Status:** read and reasoned. After M20.
- **Change:** `init` posts the disk under a fixed name, mode 666 and mounts only, before any other user exists, and never removes it. Without a disk `init` still takes the name. A server that has died leaves its name, so nobody else can take it.

### 4. A second name for the owner's connection
- **Attack, tried:**
  1. Before the server started, my program made `/srv/aaa` and wrote nothing.
  2. When `/srv/victim` appeared, it opened that and wrote the descriptor into `/srv/aaa`.
  3. After `mount -c /srv/victim /tmp/m`, `ns` printed `mount -c /srv/aaa /tmp/m`.
  4. The attacker can now replace `aaa` with a server of their own. Whoever runs the printed script mounts that.
- `name_of` takes the first place that holds the Chan (`devsrv.rs`). The "mounts only" bit does not stop this, since an open gives the Chan itself.
- **Status:** exists today, and after M20.
- **Change:** a Chan that is already posted, or is for mounts only, can't be posted again. An empty post can only be written by the user who made it.

### 5. What stays open on the console between two logins
- **Attack:** Bob leaves a program in the background with the console open, and logs out. Rights are fixed at open, so it can read what the next person types, the password too, or print a false prompt. `init` says that what a shell left running goes on.
- Also: a shell that ends with the status `halt` stops the machine (`init`, `Ok(HALT) => break`). So any user who logs in can halt it.
- **Status:** read and reasoned. After M20.
- **Change:** before each login prompt `init` ends all processes that aren't the host's owner's, or makes old console descriptors fail. `halt` counts only from the owner's shell. Say openly that r9 has no key that proves a prompt is real.

### 6. M18: one of several processes that share memory changes its user
- **Attack:** two processes share memory. One becomes `none` and runs something untrusted. It writes the other's stack, and so acts as the owner. By M18's 7.3 its `kill` or fault also ends the others.
- **Status:** not said in either sheet. After M18 and M20.
- **Change:** a write to `/dev/user` fails while the `Space` has more than one member. Check and change happen in one hold of the process table, so an `rfork` can't come in between. After an `exec` it is allowed. `#g` memory that is attached stays shared until `exec`; say so.

### 7. Note groups cross users
- A change of user does not change the note group. So a `none` program in the owner's group opens its **own** `notepg`, which the sheet allows. `post_group` then sends to every member without looking at users (`note.rs`, `post_to_all`). A `hangup` or `kill` reaches the owner's shell.
- "`none` opens those only for its own note group" can also be read as allowing `mem` and `ctl` of the **owner's** processes in that group.
- **Status:** read. After M20.
- **Change:** a write to `/dev/user` starts a new note group. `none` may open such files only if the target is also `none` **and** in its group. A post to a group skips processes of other users, unless the sender is the host's owner.

### 8. A disk that can't be mounted opens the machine
- 7.6 asks at the console if "a disk is there and the file is missing". But `mount_disk` skips a disk whose server fails, and then says "none" exactly as if there were no disk. The owner is then `r9`, with a shell, no password, and `/dev/sd0`.
- It also takes the first disk that mounts. If the first is damaged, a second disk's `/adm/owner` with `nologin` decides.
- This breaks the sheet's own rule that a fault must not lead to a login without a question.
- **Status:** read. After T9.
- **Change:** "no disk" means that `#S` is empty. Any disk that is present but not mounted counts as a fault, and `init` asks.

### 9. The host's owner is known too late
- The kernel starts as `r9`. `init` must mount the disk to read `/adm/owner`, so that mount is attached as `r9`. `usbd`, `ramfs` and `diskfs` run as `r9` too.
- After the write to `/dev/hostowner` they are an ordinary user's processes. If somebody is ever called `r9`, that user owns the disk's server, `mem` and all.
- The sheet's section 1 says that Plan 9 renames the owner's processes. Section 7 doesn't.
- **Status:** reasoned. After M20.
- **Change:** the write renames all processes of the old owner. `init` then mounts the disk again. `init` always writes the file, so that "once" is used up. `none` and `adm` are refused as owner, and existing cards must not name `none`.

### 10. `/dev/user` must be checked at the write
- **Attack:** the owner has `/dev/user` open for writing, becomes `none` or starts a child that does, and the descriptor stays. By "the check is made at open" the `none` process could now write any name.
- **Status:** ambiguous in the sheet. After M20.
- **Change:** for `/dev/user` and `/dev/hostowner` the **writer's** user at the write decides.

### 11. The raw connection, today
- All tried; output below. Anybody can forge a user, read another client's replies, reset their fids, keep a mount away with a waiting read, end the server with four bytes, or make a mount hang with half a message.
- **Status:** exists today. The bit for mounts only closes it for any process that opens the name, if it sits on the **Chan** and not on the name.
- **Why the Chan:** all copies through `dup`, `#d` and inheritance are the same Chan, and no path opens a pipe's end a second time (`devpipe.rs`).
- **Change:** say that the write of the descriptor sets the bit on the Chan, and fails while a read or write of it is under way, as `claim` does. All servers get the bit in T4, not in T7 and T8.

### 12. `.` comes first in `$path`, and `/tmp` is shared
- **Attack, tried:** a script called `ls` in a directory of mine ran when the shell did `cd` there and typed `ls`. `init` sets `path` to `. /bin`.
- `/tmp` is one `ramfs` for all. Who may write a directory may remove any file in it, by `remove(5)`. So one user can swap another's temporary files.
- **Status:** exists today, but matters only once there are users.
- **Change:** `/bin` before `.`. `/lib/namespace` binds a directory of the user's own on `/tmp`.

### 13. `#g` is not in the sheet
- `wsys` names a window's memory `#g/wsys.pid.n` for a while (`user/wsys/src/main.rs:388`). It asks for mode 700, and the device ignores that. Another user can guess the name and attach the memory, and so read or change the window.
- **Status:** read. Exists today, and after M20 if `#g` is forgotten.
- **Change:** an owner and mode for each segment, taken from the create.

### 14. Names of users
- The refused characters leave out blank, comma, quote and `#`, and the names `.` and `..`.
  - A comma adds a member in `/adm/users`.
  - A name `bob nologin` in `/adm/owner` reads as Bob without a password.
  - `newuser ..` makes the home `/usr/..`.
- **Status:** reasoned. After M20. Only the owner makes names, so it is a trap more than an attack.
- **Change:** allow only letters, digits, `_`, `.` and bytes above 127, not starting with `.`.

### 15. `/adm` itself
- Who can write the directory `/adm` can replace `owner` and `keys`, whatever the files' modes. The sheet gives no modes. `mkfs` takes the host's: my image had `/adm` as 775 and files as 664. A `keys` made that way is readable by all.
- An ordinary user can't change their own password, since only the owner can write `keys` and there is no setuid.
- **Status:** tried (the modes), otherwise reasoned.
- **Change:** `/adm` 755; `owner` and `users` 644; `keys` 600. `login` refuses if `keys` is open to others. `passwd` is for the owner, or needs a server; say which.

### 16. Files: rules that contradict each other or are missing
- The table after section 6 says that **one class alone** decides. 7.5 says `intro(5)`, where the owner may do what **any** class allows. T2 and T6 would be built differently. Pick one for both.
- T7 stops a wstat from changing the owner. `diskfs` also lets it set `muid` (`lib/diskfs/src/fs.rs:641`), which `stat(5)` forbids. The length, which needs write permission, isn't named in the sheet.
- `ramfs` needs the same rule in T8.

### 17. What all may read
- `text` readable by all gives everybody the bytes of a program in a private directory. `args` shows whatever was typed, secrets too.
- `/proc/crash` shows names, paths and addresses of all users. It has no arguments and no memory, so that worry is unfounded.
- **Change:** `text` for the user and the owner. In `crash`, others see only their own records. Say on the page that arguments are public.

### 18. Text from a hostile server
- The kernel checks a file's name for control characters, but not uid, gid and muid (`devmnt.rs`, `is_name`). `ls -l` prints them raw (`user/ls/src/main.rs:146`). So a server can send escape sequences to the owner's terminal.
- A server that answers neither a request nor its flush holds the process, and a kill doesn't end that wait (`devmnt.rs`, header). An ordinary user can't free their own process then.
- **Status:** read. Exists today.
- **Change:** the first belongs in T5: refuse such records. The second is an issue of its own.

## The points asked for

| Point | Result |
|---|---|
| Descriptors after a change of user | holds, by intent; but findings 5 and 10 |
| Mounts, shared name space | **fails** for `none` (1); holds for `login` |
| Shared environment | not said. `none` and `login` need a clean one: `$path`, functions, `$home` |
| Shared descriptor table | not said. A `none` child without `RFFDG` gets what the parent opens later. Finding 1's change covers the program `none`; for a bare change, refuse while the table is shared |
| Notes, note groups | **fails** (7) |
| Children | not said. The parent gets the status of a child of another user: `halt` (5) |
| Attached memory | not said (6, 13) |
| M18, one of several changes user | not said, would **fail** (6) |
| M18, `/proc/n/mem` | holds. But an open `mem` keeps the memory of an ended process, so it needs a limit |
| M18, words others wait on | holds: a stranger can wake at most who shares the memory, and who wakes looks again |
| `/proc` opened before a change, exec or end | holds. Name `fpregs`, `note`, `notepg`, `fd`, `segment` and `ns` too, not only `regs` and `ctl` |
| Pids used again | holds: 64 bits, never reused |
| Zombie | holds: it is not found any more |
| Broken | not said: it must keep its user, for `mem`, `regs` and `kill` |
| `/proc/crash`, console messages | not said (17) |
| Stops, steps, breakpoints, `hang` | holds for control. Not said: `hang` is inherited, so clear it at a change of user. A `startstop` that waits must look at the user again when it wakes |
| `/srv` between create and write | blocks a name; otherwise holds, but see 4 |
| `/srv`, name taken first | **fails** (3) |
| `/srv`, descriptor number | holds: the writer's own table is used |
| `/srv`, removal, `ORCLOSE` | holds. Say that the last close removes the file, whoever closes |
| `/srv`, a post by `none` | not said. `none` is never an owner, so it can't open its own 600 post |
| `/srv`, 32 places | weak: there are also only 32 pipes and 16 mounted connections in all |
| Mounts only: passed on, `dup`, `#d`, inherited, other end | holds, if the bit is on the Chan. The server's end stays with the server |
| Mounts only: several names | **fails** (4) |
| Mounts only: two users, one session | holds: a user per fid. But 4096 fids and 8 users are shared by all |
| A lying server | the owner must mount it first. Names hold; uids **fail** (18); a hang **fails** (18); shared text holds, as the key has the mount's number |
| The `ns` script | quoting holds; which server is named **fails** (4) |
| `/adm/*`, missing file, second disk, `nologin` | **fails** (8, 9, 15) |
| `/lib/namespace` | holds while the boot archive's copy comes first in `/lib`. Say so |
| `login`: open files, name space | holds |
| `login`: environment, history, note group, directory | not said |
| `login`: ^C, tries, time | not said. ^C must only start `login` again; a delay after a wrong try; the same work for an unknown name |
| False login prompt | **fails** (5) |
| Any name to `/dev/user`, `/dev/hostowner` once | 9, 10 |
| `/dev/sd*`, usb | holds: 660 or less |
| Keys, mouse, fb, `consctl`, audio | **fails** as listed (2) |
| `#` names past the name space | holds, since the check is at the Chan |
| `/env` | holds: only one's own group is reachable |
| wstat | partly said (16) |
| Files in another's directory, append-only, `new_mode` | holds by the manual |
| Exclusive files | one user can hold one open for good. Plan 9 has that too |
| `DMTMP` | nothing found; it carries no right |
| Limits | said openly in 7.8. The 8 kept places in `/srv` help little; keep some process slots, pipes and mounted connections for the owner too, or they can't log in to repair |

**More than needed**
- `ctl` and `regs` failing after an `exec`. Without setuid an exec gives no rights. Keep the check on the user, which matters once `cap(3)` comes.
- `/dev/hostowner` for `init` alone: "once, by the owner" is enough, if `init` always writes it.

**Order of the subtasks**
- T9 has `init` run `login`, which only comes in T10. Move `login` before T9, or a card without `nologin` has no shell or an open one.
- From T5 to T9 new files on a card become `r9`'s, beside the old ones of `none`. The one-user-to-another option then needs two runs. Let it take several names, or do 7.7 before T5.
- The sheet should say that until T9 every process is the host's owner. Then I see no time in which protection is worse than today.

## Question two: what was tried

I used a copy of `qa.sh` with two disks made by `mkfs`. The test program was built into the image, and `diskfs -s victim /dev/sd1/data` posted the second disk.

**Forging a user**
```
forge: Tversion: tag 65535 Rversion 8192 9P2000
forge: Tattach uname=adm: tag 1 Rattach qid 1 type 80
forge: Tcreate byadm: tag 2 Rcreate qid 100000005
forge: Twrite: tag 3 Rwrite 7
--rw------- M 4 adm none       7 Dec 30 18:55 /tmp/m/byadm      (after a mount)
```

**Two processes with the raw connection disturb each other**
```
A: Tcreate with fid 1 after B's Tversion: tag 2 Rerror 'unknown fid'
B: takes the reply to A's tag 77: tag 77 Rattach qid 1 type 80
```

**A read that waits keeps a mount away**
```
busy: mount while another reads: Some("file is in use")
```

**After the mount**
- The mount works, and shows the forged files. A second mount of the same name works too.
- Raw reads and writes are refused, with a descriptor from before, a new open, and through `#d`:
```
late: Tversion by a descriptor from before the mount: write refused: file is a mounted connection
late: read by it: read refused: file is a mounted connection
late: Tversion through #d: write refused: file is a mounted connection
```
- After `unmount` they are still refused.

**Harm to the server**
- Four bytes `ff` ended the disk's server: `ps` showed two `diskfs` before and one after. The next mount said `mount connection closed`.
- Half a message to a `ramfs`: the `mount` still hung after 5 seconds.

**Others**
- The alias: `ns` printed `mount -c /srv/aaa /tmp/m`.
- `kbdin`: the shell ran `echo typed by a program as $user` and printed `typed by a program as none`.
- `ls` in my directory printed `not the real ls`.
- `echo 5 >/dev/time` set the clock to 1970.
- `echo notegroup $init >/dev/consctl` was accepted. What ^C then did was not clear from the output, so I claim only that the write is allowed.

## Not checked

- Everything that needs users could only be reasoned, as there is no code for it.
- raspi4b, the board, x86-64 and riscv64. `wdctl` was not tried on a machine with a watchdog.
- `wsys` and `acme` were not attacked. The `#g` finding is from the code.
- Fids, pipes, sessions and places were not filled up, because of the shared host.
- `lib/diskfs` and `lib/memfs` only in parts: owner and wstat. No fuzzing.
- Argon2id, its time and its crate.
- M18's own branch was not looked at, only its sheet.

**State of the worktree:** the test program is removed, `Cargo.toml` and `Cargo.lock` are restored, and `git status` is clean. I ran `dist` again without the program. No commit, no push, and none of my machines still runs. My scripts and logs are left in `/home/dev/code/r9/m20-users/target/scratch`, which git ignores: `qa.sh`, `t1.rc` to `t4.rc`, `tree/`, `d.log`, `d2.log`. The test program's source is not kept.

## What was done about it

The design in `spike/reference/users.md` was changed; there is no code yet, so nothing is mended in r9.

- 1, 3 to 10, 12, 14, 15 and 17: taken over, in 7.2, 7.3, 7.4 and 7.6.
- 2 and 13: 7.3 has a table of all devices and says who owns what, `#g` too.
- 11: the bit is on the Chan, and all servers get it in T4.
- 16: one rule for the kernel and the servers, that of `intro(5)`. The cases, `muid` and length among them, are in `permissions.md`, which was written while this review ran.
- 18: the names are issue S-84, which needs no users. The server that holds a process is S-19, known before.
- `regs` and `ctl` no longer fail after an exec. `login` comes before `init` uses it.
