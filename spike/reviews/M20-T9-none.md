# Review of none, the name space file and the passwords of M20-T9
Verdict: not yet for `none`: findings 1 and 2 must be fixed first, and 3 with them. `lib/password` can be merged after findings 5 and 6. The parser can be merged; its findings are notes.

"Tried" means run on QEMU virt in my own copy of HEAD, or in a host program. "Read" means from the code only. The worktree is unchanged (`git status` is clean, HEAD e5b07c16).

## Findings

**1. Blocker, tried. A program run by `none` can change, rename and empty a file of the owner's that it was only given to read.**
- As the owner I made `/tmp/f`, mode 600, 16 bytes, in a `ramfs`. Then I ran `none attack stat </tmp/f`, where `attack` does three `fwstat`s on descriptor 0.
- All three worked: mode 666, name `renamed`, length 0. Afterwards `ls -l` said `--rw-rw-rw- r9 r9 0 /tmp/renamed`.
- Cause:
  - `fwstat` in `port/src/syscall/file.rs:178` ignores how the descriptor is open and leaves the decision to the server.
  - `port/src/devmnt.rs:1242` sends the request on the fid, and the fid is the owner's, as the owner attached.
  - `check_changes` in `lib/fileserver/src/server.rs:593` then checks the owner and not `none`.
- `diskfs` uses the same `lib/fileserver`, so I expect the same there (read, not tried).
- Once the disk is posted (T10), it gets worse. The program can set mode 666 on the file, or 777 on a directory given as descriptor 0, and then reach it by its path under `/n/disk`.
- The page's own example, `none awk -f new.awk <data`, is this case.
- `none` can't mend it alone. I would have the kernel refuse a `fwstat` when the process's user isn't the user the mount was attached as. `login` and every handed-over descriptor gain from that too.
- Until then the page must warn, and `cat data | none ...` is the safe form, as a pipe has no such file behind it.

**2. Blocker, tried. The command does not stay in the caller's note group, and `^C` does not end it.**
- `port/src/proc/user.rs`, `become_user`, always gives a new note group when `/dev/user` is written. `users.md` 7.3 says so too.
- A program printed noteid 31 when I ran it, and 36 under `none`.
- `none cat /dev/zero >/dev/null`, then `^C`: nothing for 4 seconds. A second `^C` only made `rc` stop waiting. `ps` then still had `none 10326 Running cat`. The same command without `none` ended at the first `^C`.
- These are therefore false:
  - `user/none/src/main.rs:6`
  - `user/libr9/src/identity.rs:26`
  - `man/1/none:30`
  - the paragraph in `login.md`, and the commit message
  - "Programs that none runs in one shell can look at each other" in the page: a second `none` got `permission denied` on `/proc/N/noteid` and `/proc/N/fd` of the first, two seconds after its start.
- `spike/reference/device-files.md:97` says a third thing: that `none` claims `^C` for the new group.

*Is staying in the group right?* No. The kernel's new group is the better isolation: two untrusted programs can't open each other's `/proc` files. What is missing is a way for `^C` to get through.
- My proposal: `none` forks. The child becomes the user. The parent stays the caller, in the caller's group, passes an interrupt on to the child's group, waits, and ends with its status.
- For the host's owner the kernel allows that note. For another caller, such as `ann`, it doesn't. There the child's side must do it, for example a helper of `none`'s that waits on a pipe.
- The author's worry about scripts is real, but staying in the group doesn't cure it, as the untrusted program can write `notegroup` itself. I ran a script with `none attack claim; sleep 1000`, and `^C` was lost for good. A parent that stays could also claim the console again at the end.

**3. Should be fixed, tried. The wait for `ramfs` takes any child, and its failure is passed over.**
- `user/none/src/main.rs:64` calls `wait()` and doesn't look at the pid. An `exec` keeps the children a process has.
- With a child that had ended before `exec /bin/none`, it said `none: /tmp: not ramfs` and ran the command at once. `ramfs` was mounted in time only by luck. An earlier child that ended well would hide a real failure of `ramfs`.
- Loop until the pid is the one forked.
- Line 47 only reports that there is no memory for `/tmp`, and the command runs all the same. I got that with a `-n` file that binds over `/boot`. The page promises that `/tmp` "is in memory and its own". I would end there with an error.

**4. Should be fixed, read. The page leaves out what `device-files.md` 95 and 97 say is on it.**
- Missing: the program can hold the console raw, can take `^C`, and can't end what it started in a new note group.
- `login.md` says nothing is run if "the process can still see a mount of the owner's". No code looks for that. An empty name space makes it unnecessary, so I would delete the sentence.
- `login.md` says `/boot/lib/namespace` is used because `/lib` can be bound to anything. `/boot` can be bound over too (tried). It gives nobody the owner's rights, as the lines are done as `none`. `#r/boot/lib/namespace` should avoid it, as a `#` name crosses no mount (read).

**5. Should be fixed, tried. `set` writes lines that `check` never accepts.**
- `lib/password/src/lib.rs:81`: costs of 65 MiB, of 17 passes and of 5 lanes all gave `Ok` from `set`, and `check` then refused the right password.
- `set` should use the limits of `Key::parse` and return `ERR_COST`. The test only tries 0 kilobytes.
- The names are looser than the kernel's `User::new`. `a b`, ` ann`, `.x`, `an/n`, `none` and 100 letters are all taken. None of them can log in, so this is a note, but `passwd` must check against `/adm/users`.

**6. Should be fixed, read. The working memory isn't wiped.**
- `hash_of` (line 147) frees up to 19 MiB of blocks as they are. The crate's `zeroize` is off, so its first hash of the password stays on the stack too.
- The early blocks let somebody test guesses without paying the full cost. `login` lives on through the whole session.
- Only the host's owner can read that memory, so it isn't a blocker. Turn on `zeroize` and overwrite the blocks before they are freed.
- The password itself is the caller's to wipe. The doc comment should say so.

**7. Note, tried. Time and older costs.**
- On the host: known name 8.8 ms, unknown 8.7 ms, two lines for one name 8.8 ms. That is right for lines of the usual `COST`.
- A line of 9 MiB took 4.0 ms against 8.7 ms for an unknown name. So once `COST` is raised, users with older lines can be told apart. The doc comment says "usual", but `login.md` promises it without that limit.

**8. Note. `salt()`.** The function is sound, as each part has its length before it. Its comment must also say: never put the password in. The function is cheap, so a salt made from a password is a fast way to test guesses.

*What I would accept until there is a decision:*
- A salt must be unique and needn't be secret. So: the tick counter read at several key presses (the prompt, and the end of each typed line), the clock, the pid, the name and the old list.
- Not the clock and name alone: cards copied from one image would then repeat.
- When `/dev/random` comes (`networking.md` 309 plans it), use that. Keys and tokens must wait for it.

**9. Notes on the parser, tried unless marked.**
- `is_whitespace` also splits at a no-break space, U+3000 and vertical tab. `login.md` says blanks and tabs. Decide on one.
- `bind $f a b` with `f=-a` takes the value as a flag, and so does a quoted `'-a'`. The test's comment "nothing in it is looked at again" isn't quite true.
- `bind -- a b` is "unknown flag", while the commands themselves take `--`.
- Blanks before `#` are allowed by the code. The page and `login.md` speak of the line's start.
- Read: a file that names itself stops at four deep, but the work is the number of its lines to the third power. A 64 KiB file of such lines would run practically for ever. Only a mistake by the file's owner does that.

**10. Notes on tests.**
- The password tests took 25.6 s. Nearly every refused case costs a full 19 MiB hash in an unoptimised build. Build argon2 and blake2 optimised for tests.
- `tests.rs:74`, `:é7`, only tests an odd length. It never gets to the check of a digit.
- In the same table, a replacement that changes nothing is silently filtered out, so a change of the format could empty the test.

## What the program can still reach, and the order
- **Descriptors 0 to 2:** finding 1. A directory as descriptor 0 can be listed but not walked through (tried), and can't be reopened with `ORCLOSE` (tried with a file). A window's file is only that file.
- **Console:** what is typed, raw mode and `^C`, by design.
- **Current directory:** only its name is kept, and it is looked up again as `none`. Good.
- **Mounts, environment, memory, `#g`:** a new name space showed only the kernel's devices, the lines of the file and `/tmp` (tried with `ns`). The variables are new, and the exec drops the memory.
- **`/proc`:** `status`, `args` and `ns` of everybody, so the caller's arguments are public, as designed.
- **`/srv` made by others:** `open_post` refuses all but the host's owner's and the user's own, and never takes one of `none`'s (read). A `ramfs` started as `none` isn't posted and has its own note group.
- **Not limited:** memory and process slots, within the places kept for the owner. The page could say so.
- **Order in `become_user`:** right. After the new groups, `/env` and `/dev/user` come from the kernel's own name space, and the result is read back. Before that only the file of lines is read as the caller, and nothing is executed. `close_from` ignores errors, which is harmless: its 64 is the kernel's `NFD`.
- A hostile `$path` or `.` that finds another `none` is outside what this command can prevent.

## Found right
- **RFC 9106:** the inputs and tag of the test are those of section 5.3, compared from memory and not with a fetched copy. The usual path of `set` also gives the same hash as OpenSSL 3.5.5 for `COST`.
- **Damaged lines, two lines for one name, a name inside another:** nobody gets in. CRLF line ends still work.
- **Comparison:** no early exit. An unknown name can't match the zero hash, as `is_known` is needed too.
- **Memory:** the large allocation fails with an error. The small ones in `set`, `remove` and `salt` would abort, before anything is written.
- **Parser:** unclosed quotes, `''`, `$`, `$$`, empty words, non-ASCII, a NUL and a 60 KB line gave no panic.
- `cargo test -p password -p command` passes: 5 and 63 tests.

## My cases, written before I read the tests, and which the tests have
- **In the tests:** variables, a descriptor above 2, a mount and the caller's `/tmp` hidden; the current directory; a line that fails and one that is unknown; a missing file; quotes, `$` and lists; truncated and damaged lines; costs out of range on reading; two lines for one name; a name's prefix; the RFC vector.
- **Not in the tests:**
  - for `none`: `fwstat` on a kept descriptor, `^C` and the note group, a child from before the exec, `ramfs` failing, two programs of `none` beside each other, a directory as descriptor 0, a caller who isn't the host's owner, `none` without a command
  - for the lines: `mount`, `unmount`, `clear` and `.` being carried out, the depth limit, blanks other than space and tab, a flag out of a variable
  - for passwords: costs out of range in `set`, no memory, time, wiping
- `check_none` tests what it says, and I see nothing in it that depends on time. Its comment "nothing else that its caller has" is more than it checks.

## Not checked
- The full gate, clippy, and the selftest itself; I read `check_none` but didn't run it.
- The Pi machines, a real disk or `diskfs`, a window, x86-64 and riscv64, and the time of a password on a Pi.
- `none` run by `ann`, and `none` without a command: my try of the second gave no usable result.
- The inside of the argon2 crate beyond its entry points.

My programs, scripts and copy of the tree are in `m20-reader/t9` (1.5 GB, can be deleted): `cases.txt`, `drive.py`, `s1.txt` to `s4.txt`, `try/`, and `tree/user/attack`. The `git archive` copy in `tree/` differs from HEAD only by that `attack` program and its entry in `user/Cargo.toml`, apart from build output.

## What was done (by the author)

- 1: the kernel refuses a change of a file through a descriptor of another user's mount, but to the host's owner (decision 103). The selftest and a test of the kernel try it.
- 2: `none` waits as its caller, passes interrupts and hangups on to the command's group and ends with its status. The selftest has it. For a caller who isn't the host's owner it is open until T10, and the page says so. The false texts are gone. It doesn't take the console back at the end: from the background that would take `^C` from the shell.
- 3: it waits for the process that it started, and a `ramfs` that fails ends it.
- 4: the page has what a program can do at the console, and `login.md` says why a caller's `/boot` does no harm: r9 has no `#` name for the root device.
- 5: `set` and the reader of a line ask the same function what a cost may be.
- 6: the blocks are wiped before they are freed. `zeroize` of the crate stays off, as it is one more crate to take in: its first hash stays on the stack, which only the host's owner can read. Open.
- 7, 8: the comments say it. The salt is decided with `passwd`.
- 9: blanks, tabs and a carriage return are between words, `--` ends the flags, and the page speaks of the first character but for blanks. A flag out of a variable and the work of a file that names itself stay as they are.
- 10: the crates are built optimised for tests, 1.3 s in place of 25.6. The two lines of the table are mended.
