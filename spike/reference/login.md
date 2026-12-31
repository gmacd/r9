# login, none, the name space file, passwd, chgrp

For M20-T9. Read on 2026-12-31 and paraphrased; no code is taken from them:

- Plan 9: `sys/src/cmd/auth/login.c`, `none.c`, `newns.c`, `passwd.c`, `sys/src/cmd/chgrp.c`, `sys/src/libauth/newns.c`, `sys/man/6/namespace`, `lib/namespace`.
- 9front: the same files but `passwd.c` and `chgrp.c`, by their differences.

What r9 decides for itself is marked **r9**. The reasons are in `users.md` 7.6.

## A new name space

- The file is opened before the old name space is gone, as it may not be found afterwards. Then the process gets an environment of its own and an empty name space, `user` and `home` are set, and the lines of the file are done in turn.
- If no line went to a directory with a full path, the process goes to where it was by name, or to `/`.
- A line that fails is passed over without a word, unless a debugging flag is on. So one file serves machines that lack some of the servers.
- 9front marks the files that it opens to be closed at an exec, and closes a server's file when the mount fails.

## The file

A line is a command with arguments, with blanks and tabs between them. Empty lines, and those whose first character is `#`, do nothing. `$name` in an argument is the variable, up to a `/`, a `.`, a `!`, a quote or another `$`. Of a list the first element counts, and a variable that isn't there is empty. The manual says that there are no quotes; the code takes `rc`'s.

| line | does |
|---|---|
| `bind [-abcC] new old` | as `bind(1)` |
| `mount [-abcC] server old [spec]` | as `mount(1)` |
| `unmount [new] old` | as `unmount(1)` |
| `cd dir` | go there |
| `clear` | make the name space empty |
| `. file` | do the lines of that file, which must be in the new name space |
| `import` | mount a directory of another machine; not in 9front |
| `chdev` | 9front's: take devices away from the name space |

**r9**
- `bind`, `mount`, `unmount`, `cd`, `clear` and `.` are there. `-C`, `import` and `chdev` aren't: there is no cache, no network and no such device. A line that isn't known is an error that is said, with the file and the number of the line: it is a mistake, and no missing server.
- A line that fails is passed over, and `-d` says why. But what `none` and `login` are for must not hang on a line that failed: see below.
- Words are apart by blanks and tabs only.
- `.` goes at most four files deep.
- A server is only used if `open_post` trusts it.

## none

`none [-n file] [command [arg ...]]`: Plan 9's gives the process its own environment and name space, writes `none` to its user, makes the new name space, and runs the command: as it is named, and then from `/bin` unless the name begins with `/`, `./` or `../`. Without a command it is `rc`, which 9front starts with `-i`. That the user can't be changed, or the name space can't be made, ends it with an error.

**r9**
- The environment is empty but for `user`, `home`, `path` and `service`: the owner's variables can have what isn't for others. Plan 9 keeps them.
- All descriptors but 0 to 2 are closed. Those can be files of the owner's, as whoever types the command chose them.
- The kernel gives the command a note group of its own when it becomes `none`, so that two programs of `none` can't look at each other. `none` itself waits as its caller, in the caller's group, passes interrupts and hangups on, and ends with the command's status, with `none: ` before it: a status such as `halt` means something to `init`. The kernel lets only the host's owner do that. For other users who run `none` this is open until they can log in (T10).
- A program can still write `notegroup` to `consctl` and so take `^C` from a script that ran it, until the next prompt of the shell.
- `/tmp` is a `ramfs` that the command starts as `none`, and the home.
- The file is `/boot/lib/namespace` by that path, as `/lib` is a union. The caller can have bound something over `/boot` too. That gives only another name space and not the owner's rights, as the lines are done as `none`. A name of the root device by `#` would avoid it, but r9 has none. `ramfs` is looked up in the new name space, where only a `-n` file can have bound something over `/boot`, and is run as `none`.
- The command keeps the console, and with it can read what is typed there: the page says so.
- The order: open the file; a child; new descriptors and environment; an empty name space; close the rest; become `none`; do the lines, so that each mount is `none`'s; run the command.
- If any step up to `none` fails, or the start of `ramfs`, nothing is run.

## login

`login name`: Plan 9's gives itself an environment and a name space, asks for the password with the console raw, and has the authentication server check it. A Delete typed there ends it, and a backspace takes a character back. If the password is right it changes the user, starts an agent for the user's keys, makes the new name space, and an environment with `service`, `user`, `home`, `cputype`, `objtype`, and the system's name and time zone if they are set. It goes to `/usr/name`, or else to `/`, and becomes `rc -li`. There is no option to skip the password. 9front wipes the password from memory once it was used.

**r9**
- It must run as the host's owner, and others get an error at once, before they are asked. A child that has become `adm` checks the password against `/adm/keys`, as only `adm` can read that. It lets nobody in if others can have changed a list there, by the rule that `diskfs` has for its groups: the root, `/adm` and the list are closed to group and others and belong to `adm` or the root's owner, as does the last change of the list. Nor if others can read the passwords. `passwd` and `newuser` ask the same, as a change by them would make a list count that `diskfs` had refused.
- It asks for the name if none is given.
- An unknown name, and one without a password, cost as much time as a wrong password of the usual cost and give the same answer. Then it waits two seconds and ends. One run is one try, and `init` runs it again: else who types `login` by hand couldn't leave it. `^C` ends it too, but not from the end of the typing to the end of the pause, or a wrong try would cost nothing.
- The password is wiped, and is never in an argument, a variable or a message.
- `none`, `adm` and names that aren't in `/adm/users` can't log in.
- After that all is as for `none`, with the name in its place, and `rc -l` in the home, `/n/disk/usr/name`. The descriptors 0 to 2 stay those of the caller, who is `init` or the owner at a prompt: opened anew they would be the machine's console, also in a window. The password is wiped before the shell's process is made.
- It starts the shell as a child and waits, and passes interrupts and hangups on. Its status is the shell's with the name before it, so that a user's `halt` isn't one of the owner's.
- Interrupts of the console come to the waiting `login` or `none` alone, if the host's owner runs it at a console: it takes a note group of its own and names itself to `consctl`, the window's or the machine's. The shell inside can't do so for a window, as its `consctl` is the machine's. Were the caller's group to get them too, a shell that waits would come back after the second one and read what is typed for the other user, and could run it as the owner. At the end the caller gets the console back. It gets an interrupt too if that ended the command, so that a script ends as before, and a hangup always.
- `init` ends the processes that aren't the host's owner's and removes their names in `/srv` and `#g`, before it runs `login` again (T10). `login` doesn't: at a prompt it would end what the owner runs as `none` elsewhere.

## passwd

Plan 9's asks for the old password, then twice for the new one, and has the authentication server set it. A new one that is typed differently the second time is asked for again.

**r9** `passwd name` is for the host's owner alone, who sets anybody's (`users.md` 7.6). It asks twice, for 8 to 128 bytes, and replaces `/adm/keys` whole, with mode 600. `passwd -d name` takes the password away, and then nobody can log in under that name.

- `/adm` and `keys` are `adm`'s, so the host's owner can't write there while the disk is served with its checks. `passwd` asks first, on the console that its caller has, and then becomes `adm` as `none` becomes `none`, with a new name space in which `/srv/disk` is mounted for `adm`. So it needs that name, which `init` posts from T10 on. `diskfs` posts its name open to all when it checks who asks, and with `-a`, which checks nothing, only for its owner.
- The keys that correct are those of the console: Backspace and Delete take a character back, `^U` all. `^C` ends it, and so does `^D` before anything else. `login` has the same keys.
- The user must be in `/adm/users`, which is looked at before it asks and again as `adm`.
- The salt is made of the clock at each key, the machine's time, the process number, the name and the list as it was, and never of the password. r9 has no source of chance yet. A salt must differ from others and needn't be secret (decision 104).
- A list that isn't there counts as an empty one, but one that a cut left aside gets its name back first, or all other passwords would be lost. Only then the lists are checked, as somebody can have put such a file there while the disk was served with `-a`.
- Of two that run at once the last one counts, and what the other did can be lost. Only the host's owner runs it.

## newuser

Plan 9 has the file server's console make a user, and a script that fills the home at the first login. **r9** `newuser name` is for the host's owner: it adds a line to `/adm/users`, makes `/usr/name` with mode 755 and `/usr/name/tmp` with 700, both the user's, and says that `passwd` comes next.

With the checks on nobody can give a file to another user, so the home must be made by the new user, in `/usr`, which is the host's owner's.

It takes the name space of `/boot/lib/namespace` first, so that it looks at the disk that it changes. A list that a killed run left aside gets its name back. After a loss of power `diskfs` doesn't serve such a disk until `diskfs -r` has done that. Then it refuses:

- a list that others can have changed;
- a name whose group has anybody but the user and the host's owner, as they could write in `/usr` for a moment, and rename the homes there;
- a user who has a process, for the same reason. A process that has become `none` keeps their mount and isn't seen, so `login` lets nobody in who has no home, but for the owner of the disk;
- any process of `none`, if there is no home: the user can have had one that was removed since, and have left a process then;
- a home or a `tmp` that is there and is somebody else's;
- a `/usr` whose group the host's owner isn't in, as they couldn't give it back.

Then:

1. As `adm`: add the line `id:name:name:owner` to `/adm/users`, with the host's owner as the one member. The server reads the list again at the next mount.
2. As the host's owner, by a new mount: give `/usr` to the group `name`, and then let the group write there. Without the need of a home this is left out.
3. As the new user, by a mount of their own: make the home and its `tmp`.
4. As the host's owner: close `/usr` to the group again, and give it back the group and the mode it had. After a cut that is the owner's own group.
5. As `adm`: take the owner out of the line.

Steps 4 and 5 are done whatever came of the others, and interrupts and hangups are held off. A `/usr` with the group `name`, or the owner in the line, shows a cut, and then the same command does what is missing.

## chgrp

`chgrp group file ...` sets the group of each file, and goes on after one that fails. With `-u` or `-o` it sets the owner instead. **r9** The same.

## /lib/namespace

Plan 9's begins with the root and the kernel's devices, then the servers under `/n` and `/mnt`, `/bin` out of two directories, the network, the user's own `tmp` on `/tmp`, and the home as the current directory. At the end it reads files for the site and the machine.

**r9** An empty name space has the root device, all devices under `/dev`, `/fd`, `/env`, `/srv` and `/proc` (`port/src/namespace.rs`), so the file starts with the boot archive. In its place in the boot archive it can't be changed on the disk.

## Open, before the code

- Until `init` posts the disk (T10) a new name space has no disk: `none` then has the programs of the boot archive, and `/tmp` in memory.
- `/rc/lib/profile` starts the windows, which only the host's owner can: for others it must not try (T10).
- The time of one password on the Pi 4 and Pi 5, before `COST` is final.
