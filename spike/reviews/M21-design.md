# Review of the design for M21 (the plumber)

## Verdict

**Not ready to write yet. The direction is right, and no finding needs another design.** Plan 9's messages, files and first-match rules fit r9.

- **Seven findings (B1 to B7) must be closed in the sheet before T2 and T4.** Four are about who waits for whom. r9 has no shared memory between processes, so the plumber is one process that must never wait, and the sheet doesn't say so.
- **7.3 can't be written from sections 1 and 7 alone.** N1 lists what is missing.
- By the rules that come with r9, a click starts only `acme` and `man`, if B7 is closed too.
- I ran 72 cases through a small program on `lib/regexp`, with rules that I wrote. Most do what they should. The table shows those that don't.

"Tried" means that program. "Read" means in the code. "Reasoned" means neither. Nothing was booted.

## Findings that block

### B1. `isfile` can stop the plumber for good, and all who send with it
*Read and reasoned.*

1. A message has `wdir` on a mount whose server answers nothing.
2. The plumber does a stat there. An alarm doesn't help: the kernel sends a flush and then waits uninterrupted (`port/src/devmnt.rs:49-57`, `:79`, `:590`). A kill doesn't end that wait either (`port/src/sleep.rs:66`, `:82`).
3. The plumber answers nobody any more. All senders wait in the same way.

Plan 9 has several server processes with shared memory for this (`fsys.c`, `fsysproc`). r9 has none.

**Change (7.3, 7.7):** The server does no file operation but on its connection.
- A child process matches each message and gives the result back by a private file, as `wsys` has them.
- After a deadline, say 2 s, the sender gets an error.
- At most 4 such children at once, as one that is stuck stays.
- The write to `send` is answered late, so T3 has to keep **writes** waiting, and not only reads.
- `include` is read by a child too.

### B2. `/mnt/plumb` in the plumber's own name space: with it it hangs, without it a kept message never arrives
*Read and reasoned.*

- **With it:** a click on `/mnt/plumb/rules` makes the plumber ask itself. A process that serves must not hold its own mount anyway, or its connection never ends (`user/libr9/src/server.rs:22-29`).
- **Without it:** 7.7 gives a started program the plumber's name space. Then `window acme` has no `/mnt/plumb/edit`, and the message is dropped after 30 s.

**Change (7.7):** The server never has the mount. The child that starts a program or does a match mounts the plumber's connection on `/mnt/plumb` first, in a name space of its own.

### B3. A plumber that hangs takes `acme` with it, and what isn't saved
*Read and reasoned.*

`acme`'s first process does all file operations itself (`user/acme/src/main.rs:25-28`). In 7.4 it would write to `send` there. If the plumber hangs or is stopped in the debugger, `acme` waits uninterrupted, so its rescue doesn't run. If the plumber **dies**, all is well: the session ends and the write fails.

**Change (7.4):** `acme` sends from a process of its own. The answer comes back as a report. After about 2 s without one, `acme` looks by itself, and a later answer is ignored.

### B4. After a plumber dies, nobody sees the new one
*Reasoned.*

Each window, `wsys`'s starter and `acme` have the mount from the start. A new plumber is another connection, so every click fails until the next login.

**Change (7.4, 7.7):** Who sends opens and mounts `/srv/plumb.user` anew when the old mount says `mount connection closed`. `acme` does the same for its read of `edit`. With M20, the owner of the post is checked first.

### B5. One reader that doesn't read stops the port for all
*Reasoned.*

1. `acme` reads `edit`. A second program has it open and doesn't read, such as one that is stopped.
2. After 32 messages "the sender gets an error" (7.2), for every click, until that program ends.
3. If the message was queued for `acme` before the error, `acme` as sender also looks by itself, and the file is opened twice.

**Change (7.2):** The limit is per reader. A full reader misses the message, and `log` says so. The write fails only if **no** reader got it.

### B6. A rules file "as a whole or not at all" can't be done as written, and its last errors are lost
*Read and reasoned.*

- `cp` writes in pieces, so the plumber knows the end only by the clunk. The kernel drops the reply to a clunk (`devmnt.rs:32-33`). An error in the last set is never told.
- A `cp` that is killed looks the same as one that ended. Half a file would be taken.
- The way 7.2 tells reasons doesn't fit either: an error string has **64 bytes** (`port/src/proc/mod.rs:216`). "The error says which name was looked for" (7.7) is cut off at a longer path.

**Change (7.3):** One write of `include /usr/x/lib/plumbing` has the plumber read the whole file, check it, and answer that write with `file:line: reason`. Rules added by hand are checked for each write, and what isn't a whole set at the close is dropped and logged. Reasons are short, and the long form is in `log`.

### B7. A message can put attributes of its own into a rule's `attr add`
*Reasoned from Plan 9's `match.c` (`verbadd`) and 7.3.*

- Plan 9 puts `$2` in first and splits after. `x.rs:/a action=showdata/`, swept, gives a second attribute. A `'` in the expression breaks the quoting.
- "Stand for one argument each" doesn't clearly cover `add`.
- An attribute given twice: Plan 9 finds the first. So `addr` or `action` from the sender wins over the rule's. `action=showdata` with a file name shows the name as a text.

**Change (7.2, 7.3):** The argument of `add` is split into names and values **before** variables are put in, and a value is quoted when packed. `add` replaces an attribute of that name. A message with a name twice is refused.

## Findings to close in the sheet, no blockers

**N1. What 7.3 leaves open** (*read; the gaps showed while writing the program*)
- Which piece is the data after a click? Plan 9 takes `$0`, which a later `matches` on `wdir` or `src` overwrites. Say: the piece, not `$0`.
- `click` is removed when a piece was taken. Section 1 doesn't say so.
- After `data set`, the piece is forgotten, and a later `data matches` works on the new data with the old click. Say that `set` ends the matching, and have the reader refuse a `matches` after it.
- "Fits the longest piece" is really the first start whose match touches the click.
- A set whose `plumb to` isn't the message's destination is skipped, before all else. Section 1 leaves that out.
- `delete` of an attribute that isn't there: the manual says it fits, the source says it fails. Take the manual.
- `$file` without an `isfile` is made from data and `wdir`. So "whole, and begins with `/`" is false for a relative or empty `wdir`. Refuse a `wdir` that doesn't begin with `/`. Names with `#` need a decision.
- When variables are put in: Plan 9 does it at reading for `matches`, `is` and `to`, and at the message for the rest. Say: at reading for all but the built-in ones. An unknown name is an error, and a lone `$` stays.
- "Put in once" is no difference: Plan 9 does so already.
- Which option of `lib/regexp`: with `one_line` a negated class takes a newline.

**N2. "Patterns for names" don't exist.** `matches` doesn't know what a name is, and "fits no pattern" (go on) contradicts "is refused" (stop). Tried: a name with U+202E goes to `edit`. Plan 9's range `¡-￿` holds these characters too. **Change:** `isfile` and `isdir` fail for a name with a control or direction character, and `log` says why. A NUL in a message is refused.

**N3. The plumber first makes `acme` worse than today.** Tried against `lib/acme/src/pointed.rs`:

| Click on the name in | Rules | `acme` today |
|---|---|---|
| `a.rs:/fn main/` | the file, no place | the match |
| `a.rs:12-14`, `a.rs:12,14` | line 12 | both lines |
| `a.rs:12.5` | line 12 | character 5 |

Also, with two `acme`s a click in the second opens the file in the first. **Change (7.4):** `acme` looks for files itself first, as now, then sends, then searches for the text. Cost: a user's own rule for an existing file isn't asked from `acme`.

**N4. "Only the first `acme` opens `edit`" has no means.** The second can't know, and when the first ends nobody listens though an `acme` runs. **Change:** a reader may open a port as the only one. The others try again when their window becomes the current one.

**N5. Clicks that are lost without a word** (*reasoned*)
- `window acme` fails, as when there is no memory. The sender was told that all is well, and for 30 s no new start is tried. **Change:** an exit status that isn't empty drops the kept messages at once and ends the starting state.
- If each message has 30 s of its own, clicks every 20 s keep the starting state for ever. **Change:** the state ends 30 s after the start, with all its messages.
- The port is opened and closed at once: the kept messages go with it. **Change:** what a reader didn't read goes back to the kept ones, if it was the last.
- A reader dies with half a message. **Change:** the same, and the message is given from its start.
- The table before section 7 says "the user is told". 7.2 has only `log`. **Change:** the plumber shows a menu of one item, as `textmenu` does.

**N6. `Plumb` in the menu can be simpler.** In 7.4 `wctl` gets the error of another process, so `wsys` would have to keep the reply to that write. It doesn't do that today. **Change:** each window gets a file `plumb`, whose read gives the packed message. The script does `cat /mnt/wsys/$1/plumb >/mnt/plumb/send || menu ...`. The script is the process of its own, gets the error, and `wsys` waits for nothing.

**N7. `man` in a window vanishes.** The window closes when its command ends (`user/window/src/main.rs`), and `man` only prints. **Change:** a script `/rc/bin/plumbman section title`, which sends the page to `edit` with `action=showdata`. It gets arguments, so no text goes to a shell.

**N8. The search costs too much if done as Plan 9 does.** Tried, 64 KiB of text, one pattern, on this PC under load:

| Search | Time |
|---|---|
| 4097 starts, click at 4 KiB | 460 to 510 ms where nothing fits |
| the same result without needless starts | 0.12 ms |

Eight patterns are about 4 s here, and more on the board. **Change:** if the match from one start begins later, go on after that place; if there is none or it begins after the click, stop. Use `find_within` with one limit for the whole message. Then 4 KiB is safe. It is enough too: a longer name is over `PATH_MAX` (256).

**N9. `showdata` with the `filename` of an existing file.** The window looks like that file and has foreign text. `Put` refuses once ("there is such a file") and writes at the second try. **Change:** the title gets an ending such as `+plumb`, so that `Put` never means the file.

**N10. `wdir` from `rc`.** Plan 9's `rc` writes it only when interactive, and writes the word as typed. **Change:** only an interactive `rc` writes it, as a whole path, and not from a subshell. `wdir` joins the hidden names in `user/libr9/src/screen.rs:53`.

**N11. `plumb -n` has no way.** `send` can't return text. **Change:** a file `trial`: write a message, read the answer.

**N12. Limits that are missing.** Half messages (4096 fids of 64 KiB, if the fid limit is `lib/acme`'s), ports, readers, and all kept bytes together. Also started programs: one loop on `send` with a `start` rule fills the 64 processes of the machine (`NPROC`). Say 4 at once.

**N13. Byte counts.** Too small: Plan 9 refuses the message. Too large: it waits for the rest, and the next message on that descriptor is taken for it. Say: too small or over 64 KiB is an error at once, and each click opens `send` anew.

**N14. "A place with a column is new for `acme`" (7.5) is wrong.** `pointed.rs` has `name:12:5` and `name:12.5`, counted from 1 in characters. Only `addr=12:5` in a message is new.

## Your other questions

- **Harmless as designed:**
  - `/src/$1` with `..` only opens a file in the editor.
  - A file that changes between test and open: `acme` must say so and not make an empty window.
  - An address can't run a command, and its search has a limit (`lib/edittext/src/address.rs:47`).
  - A device file: `acme` gives up 5 s after the last bytes (`user/acme/src/disk.rs:18`), but takes what it read. A click on `/mnt/plumb/edit` takes a message.
- **A destination of its own** goes round the rules only to a port that exists. For `edit` that is what `B` needs.
- **What a program can do:** with `rules`, run anything as the user. With `send`, open windows, as many as it likes. With a port or `log`, see each click. With `wdir`, only mislead names. Before M20 that is no more than it can do today.
- **The kernel's limits are fine:** 256 tags for 64 processes, one pipe and one connection for the plumber. A flushed read loses no message if the plumber answers in order.
- **Changes that break rules for Plan 9:** only the copy, for a set that relies on what a failed one left. I found none in `basic`. `rc -c` rules still work.
- **Order of the subtasks:** T3 must cover writes. T7 no longer needs a change in `wctl`. T8 needs the sending process, and is the largest.

## The rules I wrote

`c` and `e` are classes with a blank and a tab first.

```
c='[^ 	:,;()<>|"''“”‘’`=\[\]{}]'
e='[^ 	:,;()<>|"''“”‘’`=\[\]{}.]'
a='(#?[0-9]+|/[^/]+/|\$)'

type is text
data matches '([a-zA-Z0-9_][a-zA-Z0-9_.\-]*)\(([1-9])\)'
arg isfile /lib/man/$2/$1
plumb to man
plumb start plumbman $2 $1

type is text
data matches '('$c'*'$e'):([0-9]+):([0-9]+)'
arg isfile $1
data set $file
attr add addr=$2:$3
plumb to edit
plumb client window acme
```

The others have the same form, in this order:
3. As 2, with `/src/$1`. This is the line of a panic.
4. `'('$c'*'$e'):'$a` with `isfile $1` and `addr=$2`.
5. As 4, with `/src/$1`. This is a line of a stack.
6. `$c'*'$e` with `isfile $0`.
7. The same with `isdir $0`.
8. The same with `/src/$0`.

`ls(1)` must come before files: in a directory with a file `ls` the click would open that.

## The texts

All tried. `^` is the click. The program cuts the word at blanks, as a window does. The directory was `/w`.

| Text | Should | Does |
|---|---|---|
| `src/main.rs:12:5` at the first, last and three middle places | 12:5 | right |
| `^ --> src/main.rs:12:5` | nothing | right |
| `a.c: a.r^s:12:5: error` | 12:5 | right |
| `panicked at lib/rc/src/shell/mod.rs^:12:5:` | `/src/...` 12:5 | right |
| `main+0x4c port/src/devmnt.rs:120^` | `/src/...` 120 | right |
| `main+0x4c^` | nothing | right |
| `a.rs:12:	let x = b.rs^;` (`grep -n`) | `b.rs` | right |
| `ls -l`, on the name | file | right |
| `ls -l`, `12^:30`, with a file `12` there | nothing | **opens `12` at line 30** |
| `host^:80`, `localhost:8^0`, `http://a.rs^/x` | nothing | right |
| in `( )`, `' '`, `" ",`, `[ ]`, `“ ”` | the file | right, all five |
| `a.rs:12^.`, `see a.rs^.` | the file | right |
| `a.rs:12.^`, `a.rs.^`, `ls(1).^` | open to choice | no rule |
| `a.rs^ b.rs`, `a ^b.rs`, `a.rs^,b.rs`, `a.rs,^b.rs` | the one touched | right |
| `a b.rs`, swept | file with a blank | **no rule**; `acme` refuses such names too (`names.rs`) |
| `it's^.rs` | the file | **no rule** |
| `a=b^.rs` | `a=b.rs` | **opens `b.rs`** |
| `--file=a.rs^:3` | `a.rs` 3 | right |
| `caf^é.rs:3`, `日本.rs:3:1^`, `x😀^.rs:7`, `C++^` | the file | right |
| a name with U+202E | refused | **opens it** (N2) |
| `-1^`, `-- -^1` | `/w/-1` | right, whole name |
| `$file^` | nothing | right |
| `/bin:/usr^/bin` | nothing, not in the test's files | right |
| `../usr/x/secret^`, `./a.rs`, `//w//a.rs:3` | the file | right |
| `a.rs:/fn/^`, `a.rs:$^`, `a.rs:/it's/^` | the place | right, but see B7 for the quote |
| `a.rs:/fn ma^in/` | the match | **no rule**; `acme` then does it |
| `a.rs^:/fn main/` | the match | **file without the place** (N3) |
| `a.rs^:12-14`, `:12,14`, `:12.5` | see N3 | **line 12 only** |
| `a.rs:12-14^`, `a.rs:12,1^4`, `a.rs:12:5-9^` | the lines | no rule; `acme` then does it |
| `a.rs:12:5`, swept | 12:5 | right |
| `a.rs:12:5:`, swept | 12:5 | **no rule**; add `:?` at the end, as 9front has |
| `Makefile^:7:` | line 7 | right |
| `ls^(1)`, `ls(1^)`, `see ls(1)^.` | the page | right |
| `nothere(1)^`, `f(2)^` | nothing | right, by `isfile` |
| `s^rc`, `/usr^` | the directory | right |

## Statements of section 1

**Wrong or incomplete:**
- "`acme` sends a message to the same port when it has `Put` a file": no. It goes to the port `put`, and closing a window to `close` (`acme/exec.c`).
- "Starts at each character in turn": it counts characters but steps bytes. After text beyond ASCII it stops too early.
- "The longest piece": see N1.
- Missing: the removal of `click`, and the skip by destination.
- `wdir` "at each `cd`": only in an interactive shell (`rc/simple.c`).
- Not mentioned: a message for a port that doesn't exist gets **no** error in the source, though the manual implies one. 7.2 does better.

**Right, as far as I compared them with the pages and sources:** the message's form, `send` and its answers, a copy for each reader, `rules` with add and truncate, ports that stay, the modes and the attach, `/srv` and `$plumbsrv`, `include`, `start` and `client`, one argument for each word, `rc -c` in some rules, changes that stay after a failed set, kept messages without a limit, the fixed name space, the window's `plumb` with its cursor, and `acme`'s order in `look.c`.

## Not checked

- Nothing in QEMU or on the board. All hangs are read in code or reasoned.
- The rest of the 9front statements. I saw only that its addresses end in `:?` and that `-s` names the post.
- `B`, mail and faces. That Rust counts columns in characters.
- Sections 2 to 6, and how large `/src` is.
- `lib/fileserver` and `lib/winfs` only in parts. `users.md` only by its lines on `/srv`, mounts and `none`.
- No fuzzing. The faster search of N8 gave the same as Plan 9's in all clicks of the table, and follows from "leftmost", but isn't proved for all patterns.

## What was done about it

By the author, 2026-12-30: all changes are accepted, and `reference/plumber.md` says at its section 7 that they hold where the two differ. They are worked into the sheet, and that is read again, before M21-T2 and T4 begin.

2026-12-31: worked into section 7 of the sheet, which was written anew. There `rules`, `trial` and `one` are as said here, and what M20, M23-T2 and M18 changed is in it too.

## The second reading

2026-12-31, of the new section 7 and of T1 and T3, by an agent that had seen neither. Verdict: T1 fit to merge, T3 for `acme` too; T2 and T4 not ready to write from the text.

| Finding | What was done |
|---|---|
| A dozen places in 7.3 where two authors would differ: quotes and variables in `add`, values that can't be packed, `$3` without a value, a bad `click`, the limit of steps, names that are empty | each is said now |
| A child that matches also started programs, so two clicks could start two editors | the child only answers, and the plumber decides |
| `acme` and the plumber gave up at the same 2 s, so a click could act twice | 3 s for `acme`, and it flushes its write first |
| In `LiveServer` a read that waits held up a write to the same open file | mended, with a test |
| `> send` truncates, which was refused | it changes nothing |
| `one/edit` stays taken while a child has the descriptor | `OCEXEC`, and the children close it |
| 11 of 20 mutations of T1 and T3 survived | a test for each |

It ran the first review's rules on 52 of its texts with a pattern matcher of its own: all agree with the tables.

## The review of the rules (T2)

2026-12-31, by an agent that wrote a second parser and matcher from the design alone: 3 million random files of rules gave the same as the code. It found no way for a text to become an argument, an attribute, a program or a file that 7.3 forbids. Not fit to merge as it was:

| Finding | What was done |
|---|---|
| A word of 1000 letters before the click was refused as too slow, by the design's own search | the search goes on where a match ended; 7.3 says so |
| Names of ports with quotes didn't read back | quoted |
| A message whose attributes grow by quotes couldn't be packed, and went on all the same | refused at the start |
| Files that include each other 30 times each took time without limit, and so did a word of many variables | all files read are counted, and variables too |
| 356 MB while a set was tried | the lines are checked at each change |
| What wasn't held any more was counted, so good rules were refused | only what is held |
| `add` told wrong lines for a second write, and ports were lost with new rules | a first line, `only_ports` |
| 21 of 61 mutations survived | tests for those that matter |

## The review of the plumber (T4)

2026-12-31, by an agent that hadn't seen it, with probes on `virt`. The state machine held up; the processes around it did not. Not fit to merge as it was:

| Finding | What was done |
|---|---|
| A program killed with its group while it printed left half a message in the plumber's pipe, which then hung for good | the kernel puts a write of up to 8 KiB in a pipe whole or not at all; a started program has a note group of its own |
| Looks at a file server that has stopped didn't end when killed, and took all pipes of the machine | they count until they are gone |
| When the process that takes the requests was killed, every client hung | another waits for its end; a start gives up on a post after 5 s |
| Two plumbers started at once could both run | a post is made only if there is none, and a number is taken only if another user has the name |
| Any failed mount counted as a plumber that had ended, whose post was removed | only a closed connection does |
| A program that printed after the plumber's end was ended by a note | what programs print is read until the last of them ends |
| Each running program cost a pipe | one for all |
| `trial` gave control characters as they were | marks, as in `log` |
| The command said success when the plumber failed at its start | it waits until that is over |
| 42 of 79 mutations survived | tests for those that matter |

Left as it is: between the look at a dead post and its removal another plumber can post there. Its post is removed then, and it ends, as nobody can reach it; the other one stays.

What users can see of each other: the arguments of a program are public in `/proc`, so a text that a rule gives to a program can be read there by others.

### The second look

2026-12-31, by the same agent, at the mends. They held, and the pipe is fit to merge (S-126). In the plumber it found:

| Finding | What was done |
|---|---|
| A look that answered just as its time ran out kept its place for good; after four of them every message was refused | a look that has answered counts as gone |
| Two plumbers started at once while another user has the name both gave up | the first post stays |
| Without the process that waits for the one that takes the requests, some went on after the end | that one tells its end too |
| `gone` needed `/proc` | `#p`, as the kill |
| A program that prints ends when all processes of the plumber were killed | left so, and in the manual page |

It also saw that a plumber which lost its post ends within 50 ms.

### The third look

2026-12-31, by an agent that hadn't seen the plumber, at the mends since the second look. It went through every order of answer, time limit, close, kill and end, and found no place that is lost any more. Not fit all the same:

| Finding | What was done |
|---|---|
| With one look that hung, the 128th message after it got the same token: the plumber read from the wrong pipe, and stood still for 5 s | a token that a look has isn't given again |
| Two plumbers started at once could still both run: the number of a post was taken before the post was there, so the later one could have the lower number | `devsrv` takes a new number if a higher one is there; a test with a switch at every point |
| The test of the lost place didn't fail without the mend | what a kill finds is decided in `lib/plumber`, and the test fails without it |
| Any error of a stat counted as the end of a process | only that it doesn't exist |
| The selftest rarely started two without a post of one that ended | each second time |
| An error after the post left it there | removed |
