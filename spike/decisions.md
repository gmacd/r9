# Decisions

Decisions the planner took without asking. Newest last.

| # | Date | Decision | Why |
|---|---|---|---|
| 1 | 2026-12-25 | QEMU `virt` runs with `gic-version=2`. | Every Pi target has a GICv2, so one driver covers all three machines. |
| 2 | 2026-12-25 | One kernel image picks its machine from the device tree. | Avoids per-board builds and `cfg`s. |
| 3 | 2026-12-25 | User executables are static ELF64. | It is what the Rust toolchain emits; a loader for it is small. |
| 4 | 2026-12-25 | The file protocol is plain 9P2000. | Smallest dialect that does the job; no Unix extensions needed. |
| 5 | 2026-12-25 | Block, framebuffer and input drivers are kernel devices; file systems and the window system are user-space 9P servers. | Plan 9's split, with QNX's user-space graphics as Graham chose. |
| 6 | 2026-12-25 | Pi 500+ work runs as a hardware track beside the milestones. | It needs Graham at the board, so it must not block the QEMU work. |
| 7 | 2026-12-25 | Netboot uses the Pi bootloader's own TFTP client; the host side is an `xtask` command. | The kernel needs no network stack, which is out of scope. |
| 8 | 2026-12-25 | R9O-19 is closed without its BRK self-test. | The scripted boot check now covers a returning exception through the GIC self-test. |
| 9 | 2026-12-25 | `SCTLR_EL1.SPAN` is set, so exception entry does not turn on Privileged Access Never. | It is RES1 on the Cortex-A72, and it keeps user-memory copies simple. PAN can be added as hardening later. |
| 10 | 2026-12-25 | The tick uses the EL1 virtual timer at 120 Hz. | The virtual timer works whether the kernel is entered at EL1 or EL2, and under a hypervisor. 120 divides evenly for a 60 Hz display. |

## 11. User programs are built without FP and SIMD for now

Replaced by decision 22.

EL0 use of FP or SIMD traps and ends the process (`CPACR_EL1.FPEN = 0b01`).
User programs are built soft-float, like the kernel. Nothing saves FP
state across a switch yet, so allowing it would leak registers between
processes. Saving FP state is filed as S-4, for M9 at the latest.

## 12. FIQ and SError from EL0 are kernel faults

An SError is asynchronous and need not belong to the process that was
running, and the kernel never enables FIQ. Both stop the kernel, as they
do from EL1.

## 13. System calls take strings as pointer and length

A string argument is a pointer and a byte length, not a null-terminated
string. Rust strings carry their length and no terminator, so this needs
no copy in the user library and no scan in the kernel. Plan 9's calls are
the model for what exists, not for the C calling convention.

## 14. Path names are lexical

A path is cleaned before it is walked: `.` and `..` are resolved against
the name the current directory was reached by, and no device is asked for
a parent. This is Plan 9's later behaviour (Pike, "Lexical File Names in
Plan 9"), taken from the start because it keeps `..` out of every device
and out of the mount table.

## 15. Reads and writes go through a kernel buffer

A read or write system call moves at most `IOUNIT` (8 KiB) through a
kernel buffer and the checked copy; a longer request is a short read or
write. Devices never see a user pointer. It costs a copy; it keeps user
memory checks in one place.

## 16. R9O-49 stays open and is not fixed in the spike

The future-incompatibility warning is in the toolchain's own `core`,
rebuilt from source against target files that turn off `neon` (aarch64)
and `sse` (x86-64) for a kernel without FP. No r9 code triggers it, and
the report is already silenced in `.cargo/config.toml`. Fixing it means
changing how the soft-float targets are declared, which is a toolchain
question for Graham, not spike work.

## 17. System calls run with interrupts enabled

Found in M5-T3's review: the trap path ran every system call with
interrupts masked. Plan 9 enables them for the length of the call, and so
does r9 from M5-T3b: a long call must not hold off the tick, and a
device's close may sleep. The cost is that every system call path is now
preemptible and its shared state needs a lock.

## 18. `#` names cross no mount

A path that starts with `#` and a device letter attaches to that device
and is walked there without consulting the mount table, as Plan 9's
`namec` does. The bytes up to the first `/` are the attach specifier. The
rest is cleaned lexically, with the device as its root, so a current
directory under a `#` name works.

## 19. The stat record is 9P2000's, byte for byte

The first `ninep` stat codec ended strings with a zero byte and counted
the size field in the size. T7a changes it to 9P2000 exactly, and adds
the messages the same way, so r9 can talk to other 9P2000 systems (a
host file server over virtio is the likely first one). No 9P2000.u or
.L extensions.

## 20. A server's error text goes to the process, not through the kernel's error type

Kernel errors are `&'static str` and some code decides by them
(`ERR_NOMEM`, `ERR_SHORT`). A mounted server's Rerror text is neither
static nor the kernel's. The mount device copies it into the calling
process's error string and returns one marker error that means "the
text is already there"; the system-call layer leaves the string alone
for that marker. No device signature changes, and a server's "out of
memory" is never taken for the kernel's.

## 21. User space starts at 64 KiB

Programs were linked at 0 and the kernel took 0 for a user address, so a
null buffer in a system call made the kernel copy through a null
pointer, and a null pointer in a program read its own text. User space
now starts at `UZERO`, 0x10000: programs link there, the kernel refuses
any user address below it and maps nothing there. Plan 9 leaves the
bottom of the address space unmapped for the same reason.

## Confirmed by Graham, 2026-12-27

- Opus implements the locking and lifetime work; qwen-4 keeps narrow,
  self-contained jobs and second reviews.
- The environment table may stay growable, capped at 64 entries.
- The stat record is 9P2000's (decision 19).

## 22. The disk file system is r9's own

Graham accepted "one simple file system" at the start. FAT cannot hold
what 9P's stat carries (owner and group names, modes, long names
without tricks), and Plan 9's own (kfs, cwfs, hjfs) are each larger
than the rest of this user land. r9's has a superblock, a block
bitmap, fixed-size inodes with direct and indirect blocks, and
directories as files of entries; the stat record is stored as 9P has
it. It is a `no_std` crate tested on the host over a block trait, with
a tool in `xtask` to make and check images, and a server in user space
that speaks 9P over a block file. Writes are ordered so that a crash
leaves a file system the checker can repair without losing a file that
was complete; there is no journal.

## 23. From M6

- The interrupt key is ^C, not Plan 9's DEL: a serial terminal's
  backspace sends DEL.
- ^C notes the group that wrote `notegroup` to `consctl`, or that of the pid after it; `rc`
  claims the key before each prompt and after each foreground wait.
- An error of `rc`'s own ends a shell that is not interactive, as
  Plan 9's; a second ^C gives up the wait for a foreground command.
- `rfork` whose caller is noted during the copy fails as interrupted.
- `init` ends the machine when its shell exits `halt`.
- The local model no longer implements at `sed`'s size (Graham may
  overrule); it keeps narrow second reviews.

## 24. User programs may use Armv8.0 floating point and Advanced SIMD

Graham's choice, 2026-12-28. It is the most that every machine has: QEMU's
`raspi4b` is a Cortex-A72 whatever `-cpu` says, and its checks are needed.
Programs are built for `aarch64-unknown-none`: 32 vector registers of 128
bits, single and double precision, fused multiply-add.

The Pi 500+ (Cortex-A76) also has half precision, dot products and the
Armv8.1 atomics. A program that uses them needs a check and another way.
Nothing tells a program yet what the CPU has, and nothing needs it. No
machine has SVE.

The kernel stays soft-float, so the registers are only saved when another
program runs, when a note handler starts, and for a fork.

## 25. USB: the controller in the kernel, HID and enumeration in user space

Graham's choice, 2026-12-28, for M13. It narrows decision 5, by which input
drivers are kernel devices. The kernel has the host controller, the endpoints
as files (`#u`) and the device that serves input to programs (`#i`). A program,
`usbd`, finds the devices, reads what they say of themselves, and turns their
reports into keys and moves. Plan 9 has the same split. What a stranger's
device sends is thus parsed outside the kernel. The cost is that a USB keyboard
does nothing until user space runs; the header UART's console works before.

## 26. A disk is open for writing once

2026-12-28, M7-T5. A second open of `#S/sdN/data` for writing fails with
`file in use`, whoever asks; reads are free. Plan 9 allows it. Two file
servers of one disk destroy its files, and a program can't tell that another
has the disk. The copies of one descriptor still write together.

## 27. The home is on the disk, at `/n/disk/usr/none`

2026-12-28, M7-T5. `init` repairs and mounts the first disk that has a file
system on `/n/disk`, and makes `usr/none` there, after Plan 9's `/usr/$user`.
It always repairs: a repair that finds nothing changes nothing, and a disk that
can't be repaired is left alone and not mounted. Without a disk the home is
`/tmp`. A blank disk is not formatted: that takes `diskfs -f`.

## 28. Partitions are Plan 9's, told to `#S/sdN/ctl`

2026-12-28, M7-T6. The table is Plan 9's text in the second sector of the disk, and
`init` gives it to the kernel with `prep -p`. The kernel reads no table. Partitions
may overlap, as all do with `data`; the one writer (26) is of a sector. Unlike in
Plan 9, `data` can't be deleted, `part` for a partition that is there already is no
error, and `prep -p` without a table prints nothing, where Plan 9's deletes every
partition. `prep` has no editor, and `-w` refuses a disk that is all one file system.
A disk with partitions, or with a table that is damaged, is not tried as a whole: the
repair of an old file system there would destroy what is in the partitions.

## 40. Whoever queues a process calls one CPU

2026-12-29, M8-T6. All CPUs take processes from the one run queue. The CPU that puts
a process there interrupts one that idles, or else one whose process has used up its
slice; an idle CPU has no other way to learn of it before its next tick. A CPU that
queues the process it has just run calls nobody, since it looks at the queue next: a
process that yields, or is cut short, thus stays where it is while others idle. A
process has no CPU of its own, so one that slept may go on anywhere.

## 41. The console of a window

2026-12-29, M9-T14. Where the design left it open:

- The line discipline of the kernel's console moved to `lib/input`, and a window uses the same
  code. So ^W is a character like others in both. Only Delete differs: in a window it sends
  `hangup`, and is no backspace. In raw mode neither key sends a note.
- `window` gives its command the window's console on the descriptors 0 to 2 that are a console, and on
  0 if that is `/dev/null`, which `rc` has a command with `&` read. So `window rc -i &` works. Files and
  pipes stay, and so does `/dev/null` for output. When the command can't be run, `window` says so on
  the descriptor 2 that it was given, since the window closes at once.
- The command of `window` has a note group of its own, and ^C goes there before any shell asks.
- A write to `cons` is done at once, and its reply waits for the next frame once the window got
  more than 16 KiB since the last. That holds for any number of writers. So for each frame a window
  takes 16 KiB and one more write from each process.
- At most 128 reads and writes of consoles wait, in all windows together, which with the other 3 for each
  window and a popup, and one each for `frame`, `notes`, `start`, `sweep` and `pick`, is 208 of the 256 requests of a mount. The kernel has 128 processes with one request each, so no
  program gets there. If a client that is no mount does, its reads fail and its writes are answered at once.
- `delete` sends `hangup` to the window's note group, which ends its shell and the command it waits for.
  A command with `&` has a group of its own and goes on. A window that goes because its last file was
  closed sends nothing.
- `notegroup` without a pid is refused in a window, since the server can't know who asks.
- White on black, as `fbtext`, with a block as the cursor. A turn of the wheel is 3 rows, and
  typing shows the end again.
- A file `cons` that a server has counts as a console, so `rc` asks for ^C in a window.

## 42. A press beside a popup removes it

2026-12-29, M9-T15a. A popup, which is what `wsys` calls a window made with `-m`, has the mouse
until it goes. Its program may hang, or read the mouse and never end, and a server can't tell
that from a user who thinks. So the first press outside it, after it has come, deletes it, and no
window is told of that press. A popup that covers the whole screen would leave no such place, so
one must leave 40 columns or 40 rows free. The press does what `delete` does, so the group of the popup's
program gets `hangup`, and one that hangs ends. A popup shows no text, only what its program draws. For the same reason it can't be hidden, moved or lowered.

## 43. Where a popup goes, and what is kept for it

2026-12-29, M9-T15a. Its middle is where the button went down, not where the mouse is when the
program has started: a quick click is in the menu even if the mouse has moved on. What the mouse
did since is given to it when it opens `mouse`. The 2 s that this is kept need no timer: only a request can
tell whether they are over, so the server looks at the clock at each. A script that is not
there is noticed at once by the process that starts them; one that dies costs the 2 s.

Each such press has a number. The script gets it in the variable `wsyspress`, `window -m` passes it on as
`-p`, and while a press is kept a popup with another number is refused. So a script that is late does not
take the press of the next. One without a number, as a script that mounts it itself may make, takes the press. When none is kept, a late popup opens at the mouse, without a click. What
is kept is dropped when `sweep` or `pick` is asked: such a script needs the mouse and no popup.
The script of the press that was dropped may run already, so its popup is refused while the question waits.
After that it may come: the script that asked may be the same one.

## 44. `sweep` and `pick` take the right button, and a sweep is the picture

2026-12-29, M9-T15a. As in Plan 9, the right button answers and any other gives up. A click
answers when the button comes up, so the next question starts with no button down. A press on
the background is no answer to `pick`, and neither are fewer than 8 pixels, either way, to `sweep`. What was
swept is the window's picture, as `-r` takes it, so the border and the title are outside it.

## 45. A menu's script has the console and copies of what `wsys` was started with

2026-12-29, M9-T15a. The name space, the environment and the working directory are those at the start of
`wsys`, not those of the shell now. The windows are not mounted there: a script that needs them
mounts `/srv/wsys` itself. What it prints goes to `/dev/cons`, and it reads `/dev/null`.

## 46. `wsys` has a file `drag`, and `hidden` has numbers

2026-12-29, M9-T15b. As in Plan 9 a window is moved from the menu by holding the right button on it and
dragging. `pick` answers when the button comes up, and only in the same window, so with it Move would be two
steps, and a user who drags would get nothing. A read of `drag` waits as one of `pick` does, lets any part of
a window be dragged as its border is, and gives its number at the end. Another button gives up; the window
stays where it is then. A line of `hidden` begins with the number of the window, as two may have the same label or
none. The menu shows the line as it is. With `drag` 209 of the 256 requests of a mount can wait.

## 47. A menu lets nothing be chosen that the user did not go to, or can't have read

2026-12-29, M9-T15b, changed after both its reviews. The design has a button that is let go before the items are on the screen choose nothing, so
that a quick click never picks what nobody has seen. A menu comes in about the time that a quick click takes, and has an item
under the mouse. With that rule alone a click let go just after, or a button held still for half a second, would pick what is there. So:

- The button that made the menu come chooses only if the mouse was moved since: to another item than the one where it was pressed, or beside all. It may come back to the first one. Else the menu
  stays when it is let go, as after a quick click. A move is 8 pixels at least, along one side, and to another item: with an even number of items the mouse lies
  on the line between two, where a hand that trembles by one pixel would be a move. An item is 30 high, so the middle of the next is always far enough.
- It also has to be let go 200 ms after the items came or later. That still does something: a hand that is on its way
  as it clicks gets to another item, or lets go on it, before anybody could read that.
- A press that begins in those 200 ms chooses nothing, however long it is held: it is the second one of a double click. The menu stays then.
- A click that begins later counts at once, but with the mouse still where it lay when the items came (less than 8 pixels away) only on the
  middle item. A double click can be slower than 200 ms, and near an edge of the screen the menu is pushed away from there, so that the mouse lies on Send,
  Cut or Delete. Elsewhere it lies on the middle one, which the scripts choose with care: Scroll, or Resize, Move and Hide. On any other item such a click chooses nothing and the menu
  stays; a move of 8 pixels, also within the item, is enough. Added with M9-T19, after its review.

The numbers are `SEEN_MS` and `MOVED` in `lib/menu`. As literally designed both would be 0, and no other item be asked for.

The order is New, Delete, Resize, Move, Hide and the hidden windows, so that Delete is not in the middle: that is Resize with 5 items, Move with 6 or 7 and Hide with 8 or 9.
Of an even number the lower one of the two in the middle counts, where the mouse is; the upper one, a pixel higher, chooses nothing without a move.

## 48. `menu` makes its window itself, and its errors go where the script's do

2026-12-29, M9-T15b. `window -m menu ...` would have the menu's descriptors be the console of a popup, whose text
nobody sees. `menu` opens its popup itself, and keeps its own descriptors: the choice goes to 1, for the
script, and errors to 2, which for a script that `wsys` starts is the machine's console. `window`
says there too what it can't do for New. It has a note group of its own and names that to its console, so a press beside it ends
it though it hangs. The size of the machine's screen comes from `#f/fbctl`, as `/dev/fbctl` may be of a window.
A menu that `wsys` refuses, because its press is over, prints nothing and is no error.

## 49. A child of `winmenu` does all but a new window

2026-12-29, M9-T15b. The windows are mounted in the name space of that child only. The shell of a new window
so has the name space and the variables that `wsys` was started with, but for `wsyspress`. For New the script
becomes `window` by `exec`, so no shell waits for the window to close. Since T16 `window` returns by itself (54).

## 50. ^C drops all that was typed and not read

2026-12-29, M9-T14b. What is typed while a program runs is for that program, so what it left goes with it: whole lines,
the rest of a line that was read in part, ends of file, and what came raw before raw mode ended, and not only the line that is being typed
as M6 had it. Delete does the same in a window, and takes the unfinished line off the window too, as it has no echo of
its own. The rule is in the line discipline, so the kernel's console and the windows can't differ. What is typed after the key
stays. In raw mode ^C is a byte as others and drops nothing. A program that has `kbd` open gets ^C as a key, so `cons` is left alone. `wctl delete`
drops nothing, as the window goes.

## 51. The shell writes the name of the program it waits for to `/dev/label`

2026-12-29, M9-T14b. `wsys` can't tell which program runs in a window, and no process knows whom a shell waits for but the shell. So an interactive `rc`
that has the console's keys does it, and nothing is new in the kernel or in the windows' files.

- The label is read before each program and put back after it, so that of `window -l` stays the shell's. If it isn't the one
  that `rc` wrote, somebody else has set it, and it stays: `echo mine >/dev/label` names a window. So a program that sets the label itself
  and doesn't put it back leaves it.
- A pipeline has the name of its last program, which is the one that writes to the window. Names are taken from what is written, as the children
  work out the words: `$x`, functions, built-ins and blocks of several commands are passed over for the program before them.
- After ^C the shell puts its label back, also when a second ^C gave up the wait and the program goes on.
- A script has the name it was called by. The shell that runs it isn't interactive and labels nothing.
- A nested `rc` finds the label `rc`, which its shell gave it, and puts that back after each program. If it is killed while a program runs, that one's name stays.
- `/dev/label` is looked up each time, so a shell in a window labels its own, whichever window it was started from. The shell that waits for `window` has the label `window`.
- `exec doom` leaves the label `doom`.
- The name is the last part of the path, at most 64 bytes, which is what a window takes, cut between characters, with `?` for control characters and what is no UTF-8.
- An error is ignored without a word. Without a `/dev/label` that is one failed open for each program.
- A new label now draws the title and not the whole window.

## 52. `halt` tells `init` by a note, and the kernel gives `init` the boot argument

2026-12-29, M9-T16.

- `init` waits for its own shell only, so the status `halt` of a shell in a window reaches nobody. The function `halt` of the profile now
  writes the note `halt $pid` to `init`, whose pid is in `$init`, and then ends its shell with `halt` as before. Every shell inherits it, so `halt`
  ends the machine from anywhere, also from an `rc` started in the first shell, which only ended itself before. A profile of a user's own that has the old `halt` works
  as before in the first shell, and in a window ends that shell only.
- `init` waits until the shell that the note names has ended, so that it runs its `sigexit`, and then ends all others. It waits 2 s at most for all such shells together, so one that hangs doesn't keep the machine.
  Up to 8 are remembered. A note without a pid ends the work at once. In a subshell `$pid` is that of its shell, which goes on for those 2 s, unless it ends by itself. The shell around a nested `rc` is ended without its `sigexit`.
- The note is written in a subshell, so that a wrong `$init` can't keep `exit halt` from being run.
- A note that comes just before a wait doesn't end it. So `init` sets an alarm of 100 ms until its main program has seen the note.
- The kernel hands `init` one boot argument, `windows`, as `windows=no` among its arguments, and `init` puts each argument with a `=` in the environment. Others are not passed: the firmware of
  a Raspberry Pi adds many of its own.

## 53. The profile starts `wsys` with `&`

2026-12-29, M9-T16. The design has the line without it. With it the serial shell comes whatever `wsys` does: hang, come slowly from a card, or wait for a server that hangs.
Two things follow. What `wsys` says can come after the prompt. And what a profile of the user's own binds after this line may or may not be
seen in the windows, so the line is the last.

- The profile binds `$home/bin/rc` before `/bin` also with `windows=no`, if the directory is there.
- Each login runs the profile. `wsys -i` does nothing, and says nothing, if a window system answers already. When it was killed, the next login
  brings the windows back.
- `wsys -i` asks that first, so it is quiet in a window too. When the screen, the mouse or the keyboard is in use it tries again for 2 s each: another login may be starting the windows,
  or a window system that was killed may be ending. If another program has the screen, its error comes that much later.
- `wsys -i name` runs `/bin/name`, without arguments, as it runs the scripts of the menus: with the name space and environment of the login, a note group of its own, and nobody who waits for it.

## 54. `window` returns once its command runs, and has the error as its status

2026-12-29, M9-T16. A child becomes the command, and `window` waits on a pipe that the child's `exec` closes. The error of what can't run is said on descriptor 2, as before,
and is the status. `window -w` is the old way. The command's note group is not that of `window`, which so can be interrupted while it waits for the window system.

- A command keeps the files that `window` was given, so a backquote or a pipe around `window` waits for the command and not for `window`. Give it another output there.
- `winmenu` shows the error of New in a menu of one item, which a click closes. `menu` can do it when there are 24 windows, as a popup is beside them, and nothing is new in `wsys`. This replaces the `exec` of 49.
- Errors of `winstart`, and of a menu's script itself, go to the machine's console, which is the serial one.

## 55. `--no-windows` in `xtask`

2026-12-29, M9-T16. `qemu`, `qemu-args`, `netboot` and `image` have it. For QEMU it is `-append windows=no`, for the board a line in `cmdline.txt`. On a card
that is written already that file can be made or changed by hand: it is on the first partition, which is FAT32. `netboot --expect` with the lists
of `boot-expect` needs the option, as `selftest` wants the whole screen.

## 56. What is typed after ^C in a window is read when the note is out

2026-12-29, after M9-T14b. Another process of `wsys` sends the notes, so a line typed right after ^C could be read by the program before
its note came, and `rc` then dropped it. Now the reads of a window's `cons` wait from when a note of its keys is queued until the
sender reads `notes` again, which it does only after its write to `notepg`. Other windows, `mouse` and `kbd` don't wait.

- Nothing waits while nobody has `notes` open, so a sender that has ended stops no shell, nor for a note that the full queue dropped.
- `notes` can be open once at a time, as one sender's read says nothing about another's note. When it is closed its read fails.
- Two windows with one note group each have their own note in the queue. Before, the second was left out if the first still waited.
- A read that waits when the note is given to the sender may be of the program that the note ends, as with `cat`. Its flush can come
  after the sender's next read, so such a read is passed over, and the line goes to a read that comes later. With ^C and a line in one
  write to `/dev/kbdin`, 8 of 40 lines were lost with `cat` reading; now none is.
- Such a read is not answered with an error. A reader in another note group, as `cat /dev/cons &` in a window with its shell, or one of a
  group whose process has ended, gets no note, and would take the error for the end of its input. It waits on, and after `FLUSH_MS` (1 s)
  it is as any other. `wsys` has no timer, so a line that such a reader alone waits for comes with the first request after that second,
  such as a key or a move of the mouse. If a flush takes longer than the second, the line can be lost as before.
- A read that starts after the note was given and before it is posted is not passed over, and can still get the line.

## 57. What a program sees of a window's new size

2026-12-29, M9-T18. Each opening of `fb` and `fbctl` is of the size that the window had then. After a resize it fails with `window resized`, and
a new one works. `M9-windows.md` has the rest.

- `fb` can be opened anew while the old opening is there. If a program had to close it first, the window would show its text for a frame.
  Only one of the same attach may do so. Two programs of one mount look alike to `wsys`; `M9-windows.md` has the rule for them.
- The error stays for the old files also after somebody opened new ones, so an old program can't flip another's picture.
- `Pixels::flip` returns `Flipped::Shown` or `Flipped::Resized`, which the compiler wants looked at. Nothing else in it is new, so a program has one way to find out.
- `mouse` says it by an `r` in place of the `m` of the next message, or in a message of its own when there is none. `Pointer::parse` takes both letters, so
  a program that doesn't care needs no change. The kernel's `mouse` never says it.
- The size isn't in the message, as rio's isn't: it could be old by the time it is read.

## 58. The mouse on a window's border and title

2026-12-29, M9-T18. As in rio button 1 or 2 on an edge or a corner moves that, and button 3 on the border or the title moves the window. In addition **button 1 on the title moves the window**,
which rio, without titles, has not.

- The border is 2 pixels wide, so an edge can be held up to 4 pixels beside the window too, with buttons 1 and 2 only. There the window goes before those below it. `REACH` in `lib/winfs/src/edges.rs`.
- A corner is the last 16 pixels of an edge.
- An outline shows the new place, and the window gets it when the button is up: each size takes new memory. Another button gives up, and so does
  another size that the window gets by `wctl` meanwhile, as the edge isn't under the mouse then. Moving is seen at once, as before.
- With buttons 1 and 2 nothing moves before the mouse has gone 4 pixels, as a hand trembles in a click.
- Each of these presses makes the window the current one and the highest, but not that of button 3.
- The upper border of a window at the top of the screen counts as its title, since there the mouse is easily pushed as far up as it goes.
- The least size is that of sweeping, 8 pixels each way. `window -r` can still make a smaller one, as before.

## 59. Two clicks on a title

2026-12-29, M9-T18. They have the window fill the screen with its title and border in sight, and two more have it go back.

- They are two clicks when less than 500 ms lie between the presses, by the time in the mouse's messages, so a busy machine doesn't change it, and less than 4 pixels
  each way, as a click may move. The second press counts, not its release.
- The first is an ordinary press on the title: the window is raised, and moves if the mouse does. Then it was no click. Nor is it when another button, a click elsewhere or `hide` comes between.
- A window has an old place from when it fills the screen until it goes back or gets another size. So one that was moved, hidden or brought back meanwhile goes back to its old size and place,
  and one that was resized fills the screen again and then goes back to the new one. A `resize` to the size it has is no other size.
- Without the memory for it nothing happens.

## 60. Resize in the menu

2026-12-29, M9-T18. New, Delete, Resize, Move, Hide. It reads `pick`, then `sweep`, and writes `resize` to the window's `wctl`. An error is shown in a menu of one item, as for New.

- With no window hidden Resize is under the mouse when the menu comes. A stray click there asks for a window, with the cross. Nothing changes until a window was clicked and a rectangle of 8
  pixels was swept out, and the left button gives up at either.
- Between the two questions the cross is gone for the start of one `cat`. A press of the right button in that time opens another menu.

## 61. Selecting text

2026-12-29, M9-T19. After `rio(1)`, by its manual page alone.

- A place is the gap between two characters nearest to the mouse. Two clicks select what is in brackets or quotes just inside of one, else the line at one of its ends, else the word. Quotes count within
  a line, brackets over lines. A line comes **without its newline**, so that pasting it runs nothing.
- The first click in another window only raises it, as before.
- Past an edge the text scrolls. There is no timer: while the button is held a frame stays due, and the text moves when one is composed and 40 ms are over.
- The selection stays when a key is typed. In rio the key would replace it, but here text that a program wrote isn't changed.

## 62. What cut, paste and send do

2026-12-29, M9-T19. Text that a program wrote, or read, stays as it is, as the design leaves changing it out.

- **Cut** copies, and takes out only what of the selection is in the line that is typed and not complete. If output came into that line, it only copies.
- **Paste** types at the end, not over the selection. **Send** types what `snarf` has, not the selection, with a newline if it has none, before the pending line, which is there again after it.
- What is pasted holds no keys: control characters are left out but for tabs and newlines, a return is a newline, and this is so in a raw terminal too.
- A text with a line of more than 256 bytes is refused whole, as the line's end would be lost and its start run. More lines than the 4096 bytes of input wait, and go on with each read. Other keys are dropped
  meanwhile, and ^C and Delete drop the rest. One paste for each window waits at a time.
- A paste goes to `cons`, also when a program reads `kbd`.

## 63. The menu for text

2026-12-29, M9-T19. Cut, Snarf, Scroll, Paste, Send, by `textmenu`, which writes the word to the window's `wctl`. Scroll is under the mouse: it loses nothing and runs nothing.

- **Scroll** has the view stay where it is though more text comes, or go to the end and follow again. rio stops the program instead.
- With no middle button, **Shift and the right button** are it.
- The middle button beside all windows starts nothing now. Its script had nothing to do there, and the mouse would have waited 2 seconds for its menu.
- An empty selection leaves `snarf` as it is.

## 64. The scroll bar

2026-12-29, M9-T19. One column wide, so that the text keeps its grid. The left button scrolls towards the start by the rows above the mouse, the right one towards the end, both again and again, first after 400 ms
and then every 80. The middle one goes to that part of the text. Only the current window's bar takes the buttons; on another's the menus come.

## 65. `snarf` and `text` are read as they were at the open

2026-12-29, M9-T19. It costs a copy of `text` for each opening, so there are 16 at once. `snarf` changes at the close. Whoever keeps 16 open keeps others from the files, but not from the menu.

## 66. Programs move the mouse, four times for each thing the user does

2026-12-29, M9-T19. The limit isn't in Plan 9. `mousein` takes `A x y` without buttons for it: with them, a press that came at the same moment would be lost.

## 70. acme reads `/dev/snarf` at each paste and writes it after each cut

2026-12-30, M10-T8. It is read only when something is pasted, also by the chord, and written before a command runs or acme waits. What was cut and couldn't be written yet
is newer than the file, so that is pasted.

- **Too much for the file** (512 KiB): what a write that breaks off leaves is a part of the text, so acme then empties the file. It says so in `+Errors` and pastes its own copy. Leaving the older text there would have
  other windows, and acme too, paste something else than what was cut last.
  For a moment the file has the part: a write that is refused doesn't undo those before it (decision 65).
- **An empty file means acme's own copy only after that**, and else nothing: another acme may have emptied it for a text of its own.
  Of two that each had too much, the first can't tell.
- A file that can't be read is told of, and acme's own copy is pasted.

## 71. acme lays out anew before it takes a press in a window of another size

2026-12-30, M10-T8. The process that reads `mouse` passes on that the size changed, in front of the message that said so. acme draws all then, which finds the new size. A size that
leaves room for only one column loses how the columns shared the width, as each layout starts from the one before.

## 67. Debugging: frame pointers, names in the programs, a few Broken processes

Taken on 2026-12-30 so that M17 can start; section 9 of `reference/debugging.md` has the choices. All programs have frame pointers, and a table of names
in their file, about 11 % more. At most 4 crashed processes are kept. A crash doesn't print its stack by itself. A stop also returns for a process that is asleep in a
call, unlike Plan 9's. The debugger is a small one of our own. Until M20 anybody may debug any process, as anybody may kill it. Lines in stacks (T13) are decided in 76.

Frame pointers were to be looked at again above 3 %. Measured in M17-T1, in instructions under QEMU: `sed` takes 4.2 % more, the command checks as a whole 0.7 %.
It was looked at, and all functions keep them, also those that call nothing: a crash in such a function then has a sure caller. With records only in
functions that call others `sed` would take about 1.7 % more. The time on the Pi is still to be measured. Graham may change this.

## 72. The times of processes are counted at each way into and out of the kernel

2026-12-30, M17-T11. Each CPU reads the generic timer's counter when a program enters the kernel, when it goes back, and at each switch. It adds up in its own `Mach`,
and `sched` puts the sum into the process's slot, in the hold of `procs` that it had already. The other way was to ask at each tick what runs, which costs nothing at a call.
But a program that sleeps and wakes with the ticks would show no time, or far too much, and a short command always none.

- Cost, in instructions, counted by QEMU with `-icount`, on one CPU: a null call (`nsec`) 488 before and 541 after, a `sleep(0)` with its two switches 2158 and 2214, a byte through a pipe to
  another process and one back 18420 and 18516. The time on the board is not measured.
- An interrupt counts for the process that it comes in, and so does a wait for a lock. The scheduler and an idle CPU count for nobody.
- `status` of a process that another CPU runs is behind by a slice at most. To look into the other CPU's `Mach` would need an order between its fields.
- `status` has six times now, as Plan 9 has them: user, system and real, and the same of the children that were waited for. The line is 136 bytes and not 100; what was there is where it was.
- The wait message is that of wait(2): pid, three times, and the exit string in quotes. Nothing read it but `libr9`, whose `await_child` still gives `<pid> <message>`, and whose `wait` has the times too.
  A buffer that is too small for the message is still an error, where Plan 9 cuts the text.
- `ps` shows the user and the system time after the pid, as minutes and seconds, and with `-r` the real time before them. Our `ps` has the pid first, as before.


## 73. A process keeps the file of its program open, and `text` reads through that

`/proc/<pid>/text` must read as the program that runs. Three ways were weighed:

- **The name.** Costs nothing until it is read, but after a rebuild it is another file, and its names would be wrong without a sign.
- **A second Chan that isn't open.** Costs a message or two at each exec from a file server, and a removed file can't be opened through it any more.
- **The Chan that the exec opened.** Costs nothing at the exec, and a removed file can be read for as long as it runs. It holds one open file at its server for each program that runs, and a removed program's blocks
  are free only when it ends. A child of a fork shares the Chan.

The third. A read goes through the kernel at the reader's own offset, so readers don't disturb each other. For a script it is the interpreter, whose memory it is. The programs of the kernel's own boot have
no file, as they are loaded from the archive in memory; a read says `process has no text`.

What that changes outside `/proc`, tried on both kernels in the review:

- A program that runs keeps its file server alive, as an open file or a current directory does. After an unmount, `diskfs` goes on until the last program from it has ended, and a second one on the same disk is refused with `file in use`.
  `halt` is as before: it ends the programs first, and the disk is clean.
- A power cut while a removed program runs leaves its inode and blocks to repair, as with any removed file that is open. Both are S-73.
- A file that only one may have open (`DMEXCL`) can't be executed a second time while the first runs.
- `cp` over a running program writes in the same file, so `text` gives the new bytes without a sign. `mv` and `path_replace` make another file. A mark can be made later from the `Edition` that the exec has already.

The name with that `Edition` is the way back, if the unmount turns out to be a nuisance. The name alone isn't: it would show another program without a sign.

`mem` loads the other space for each copy, rather than map its page by its address: a walk by hand needs a temporary mapping, with its own invalidation, for each of four tables and the page.

## 74. A new program is entered through the frame of its exec

2026-12-30, M17-T6. A process that hangs after an exec must have registers when it stops, and T8 will write them. An exec used to jump to its program and leave the frame of its call unused. Now it writes the
program's first registers over that frame, and returns as any call does. So there is one way back to user mode for a process that came from there, notes and stops need no case for an exec, and nothing has to be dropped by hand
before a jump. The first run of a process still jumps, as it has no frame, and can't be stopped before its first instruction.

Where we leave Plan 9 in the stops: a wait is over for a process asleep in a call too (decision 67); a `start` takes back a stop that has not come, and ends another's wait with `process not stopped`.

## 75. A process that is kept after a fault has nothing that others wait for

2026-12-30, M17-T7. The design had a Broken process close its files and sleep in the kernel until a `kill` wakes it, and a caller that is short of memory wait for its end. That end could need a file server, which may be the one
that is short of memory. So:

- It gives back at the fault all that it shares: its files, the file of its program too, and attached memory, which may be a device's or keep one open. Its own memory, its text and its registers stay. So `text` of a Broken process
  says `process has no text`, and a crash doesn't keep a disk in use (S-73). `/proc/crash` has the program's path and edition, from which a debugger gets the names.
- It never runs again. Whoever ends it frees it on the spot: the write of `kill` returns when its memory is back, unless its CPU hasn't let go of it yet or another process is ending it.
- A shortage ends all of them, and the request is tried once more, also when another process has just ended them: a fork, an exec, `brk`, a page to be copied for a write, shared memory. The kernel heap isn't among these, as they hold almost nothing there.
- So "it is in `/proc`" isn't "it runs" any more. `libr9::has_ended` tells, and `init`, `rc` and `doom` use it. `halt` doesn't wait for a `diskfs` that crashed.
- 4 are kept, `/proc/broken` takes 0 to 8, and one of more than 64 MiB is not kept. During the kernel's own checks at boot the number is 0.
- `ps` shows them as `Broken`, and they count as processes: `kill name` prints their line too. `broke` prints the lines for all of them.

## 76. Stacks have the file and line of each call, and of nothing else

2026-12-30, M17-T13, decided by the user. Each program and the kernel gets a table with a place for each return address: about 0.63 MB for all programs, 0.19 MB of it in the boot image, and 0.08 MB for the kernel.
A place for every instruction would take 2.33 MB (`checkpoints/M17-T13-cost.md`). What is given up is the line of a fault that isn't at a call; the function and the distance into it are still shown.

- The place is the line in r9's own code where the compiler has put a function of Rust's library there. A C program has its own files.
- Where the compiler has put a small function of r9's own into another, the place is that in the outer one, whose name the line has. This was chosen by the agent after the review, and not asked: the place in the inner one was in another file for 41 % of the kernel's calls.
- Paths are short and from the top of the tree, as `port/src/proc/text.rs:41`, so that a click can find the file (M21).
- A return address belongs to the call before it, so 4 is taken from it first, as for the names.
- A program that isn't the one that ran gives no lines, as it gives no names. A panic prints its stack also when the table is damaged.
- If the tables come out more than a quarter larger than this, the user is asked again.

## 80. `kill` prints each command in a subshell

2026-12-30, S-80. `kill name | rc` ended at the first process that was gone by then. An error of `rc`'s own still ends a shell that isn't interactive (23),
as in 9front. So the lines are `@ echo kill >/proc/N/ctl`, and one that fails ends only its subshell.

## 81. `dd` has no EBCDIC

2026-12-30, M19-T1. `-conv ascii`, `ebcdic` and `ibm` are refused by name. They need three tables of 256 codes for tapes that nobody will read here.

## 82. The shell keeps its history in a file, `$history`

2026-12-30, M19-T7. Plan 9 looks through the text of the window, which is gone with the window, and M19 wants history across restarts. So an interactive `rc` adds each
line of commands to `$home/lib/history`, which is only added to and which only its owner may read; until M20 that isn't checked. `"` and `""` are as in Plan 9.
All shells share the file. Nothing shortens it: 100 commands a day are about 1 MB a year. There are no keys to go back through it, as the text of a window can be edited and sent.

## 83. The arguments of a program: 512 KiB

2026-12-30, S-101. The limit is by size and not by count: a quarter of the stack, 16 bytes for each argument included. It replaces 64 arguments and 8 KiB. Plan 9 has
400 KiB on a PC and 1 MiB on the Pi. More would need a larger stack, whose pages every process has from the start.

## 84. Users and permissions (M20), decided by the user

2026-12-30. All eight recommendations of section 9 of `reference/users.md`:

- A user is a name, one for each process, and there is no setuid. The user of this machine is called `r9`.
- The person at the machine is the host's owner, and may become any user by a write to `/dev/user`. `cap(3)` comes with the network.
- Posts for mounts only, so that servers can believe the name. They come first, as they also cure S-85 and need no users.
- `nologin` on the user's card for now. Passwords are in M20, and only the host's owner sets them.
- One's own processes may read each other's memory, unless a program closes itself with `private`.
- The cards that exist are changed once by hand by the user, after a copy. Nobody writes to a card before T9 is ready and that step is written.
- Argon2id from the crate `argon2`, in `login` and `passwd` only. The user has seen the facts and agreed to 0.6.0, pinned to exact versions, when T9 comes. First the RFC's vectors are run on our targets, and the time for one password
  is measured on the Pi.
  - It is MIT or Apache-2.0, and so are the 10 crates that it brings: base64ct, blake2, block-buffer, cmov, crypto-common, ctutils, digest, hybrid-array, typenum, and cpufeatures, which is for x86-64 only.
  - Without its default features it builds without std and without an allocator for all three architectures. It takes about 32 KB in a program on aarch64.

## 85. The plumber (M21), decided by the user

2026-12-30. All six recommendations of section 9 of `reference/plumber.md`:

- Plan 9's messages, files and rules, with the changes of 7.2 and 7.3. No rule that comes with r9 starts anything but `acme` and `man`, and none uses a shell.
- The sources of r9 are on the card, under `/src`, and not in the core in memory.
- Stacks have file and line: M17-T13 is decided so, and with r9-spike1-4d.
- The windows' menu gets `Plumb`, and `acme` sends with button 3.
- M21 starts after M20-T4.

## 86. `halt` waits up to 10 s, for shells and for programs with a window

2026-12-30, S-82 and S-68. The user decided: 10 s, a word after 2 s, a second `halt` ends the wait, and `acme` saves its text. How it is done:

- `init` has the windows deleted by a process of its own, as a window system that hangs must not hold `init`. `wsys` has a new file, `groups`, with a process of the note group of each window.
- The window of a shell that halts stays until its `sigexit` is done.
- A second `halt` counts from the moment that the word was said. One that comes in the first 2 s ends the wait then, and so two at nearly the same time have as long as before.
- The kernel's console isn't on the screen. So the word is in a window too, which takes the second `halt`. At the serial console the first shell takes it, or `init` when that shell is gone.
- The server of a disk has its own 15 s after that.
- `spike/halt-check.sh` tries all this, and is in the gate.

## 87. A post for mounts only

2026-12-30, S-85 and the first part of M20-T4. A file in `/srv` that is made with `DMMOUNT` (0x10000000) in its permissions is only for mounts.

- The post claims the Chan for the kernel, which a mount did until now. So there is no moment between them, and it holds for every descriptor of that Chan, that of the server's parent too.
- Only what could be mounted can be posted there. Otherwise a program could post the console that it shares with others, and nobody could use that any more. A pipe that it shares it can take from the others so, as it could before by a mount.
- The bit is Plan 9's for a mounted channel, and is in the file's record. `ls -l` doesn't show it.
- The owner and the mode of a post, and one post for a Chan, are left for the rest of T4.

## 88. The root of a new file system is 755

2026-12-30, M20-T7. `diskfs -f` and `cargo xtask mkfs` made it 777, which said nothing while nothing was checked. With the checks on, everybody could make files in it, and remove or rename those of others.

- It belongs to who makes the file system, as before. `ramfs` kept 777 until T8 (decision 102).
- A file system that is there keeps its mode, and so do the directories that were made in it, which are 777 too. Who can write the root or `/adm` can put a list of their own at `/adm/users` and lead every group by it. So the user's card needs more than a `chmod` of its root when it is handed over (T9), and `diskfs` uses a list only if nobody but `adm` and the root's owner could change it now. It goes by the owners of the root, of `/adm` and of the list, by who changed the list last, and by the bits for the group and for others. The group's bit counts because the list itself says who is in the group. The disk can't show what was done before: with `-a` anybody can set any owner, in an open directory anybody can move files of others, and a `touch` accepts what is there. Three reviews found such ways. So the rule guards a disk that was sound, and doesn't make one sound: that is one step of the hand-over, with the disk not served (T9).
- Who writes over a text of somebody else's is written to the disk before the text, at the cost of one more write when the writer changes.
- `cargo xtask mkfs` leaves out the bits that let the group and others write, as they come from the umask of the machine that it runs on, and makes files for `r9`, as those of `none` are nobody's.

## 89. In `/adm/users` only the name counts

2026-12-30, M20-T7. A line begins with a number and a name. Files have the name on the disk, so the number says nothing, and one that differs from the name or is there twice isn't refused. Of two lines for one name the first counts.

## 90. Which programs replace a file whole, and which write in place

2026-12-30, M15-T4.

- `cp`, `mv`, `ed` and `sort -o` have all of a file's new contents before the old one goes, so they write beside it. `>` in `rc`, `tee`, `sed`'s `w` and C's `fopen` give a stream to others, which may read it while it grows, and have no moment at which the file is done: they write in place, as in Plan 9. A script that wants a file whole writes another and uses `mv`.
- A replaced file is a new one: its qid changes, it belongs to who wrote it, and who has the old one open keeps that. It needs room for both on the disk. Plan 9's `cp` and `ed` write in place.
- What can't be replaced is written in place without a word: a device, a file that something is bound to (for `mv` in one directory that is an error), a directory that takes no new files. A full or broken disk is an error, and the old file stays.
- The new file is `name.~PID.N`. One that a loss of power leaves is removed by `diskfs -r` since S-90.

## 91. `diskfs -r` ends a replacement that was cut short

2026-12-30, M15-T4. 9P has no rename over a file that is there, so there is a moment in which nothing has the name: the old file is `name.~old`, and the new one has its own name for now. Only a program that wrote the file again put that right, so another found no file. Now `-r`, which `init` uses at each start, gives `name.~old` its name back if nothing has it.

- It is done at the start and not by whoever misses the file, as another program may be in the middle of a replacement then.
- The old file is not removed. If the new file is in place, the old one stays as `name.~old` until the next replacement.
- The check of the disk sees all names anyway, so a start without such a name costs nothing more, and one with it reads only the directories that have one.

## 92. The kernel has frame records only in functions that call others

2026-12-30, M17-T12. Programs have them in all functions (67). For the kernel that was measured, and is far over the 3 % at which 67 says to look again. Instructions, counted by
QEMU with `-icount` on one CPU, the same programs in each kernel; `checkpoints/M17-T12.md` has how.

| | none | all functions | only those that call |
|---|---|---|---|
| a null call (`nsec`) | 484 | 558, +15 % | 510, +5.4 % |
| `sleep(0)` | 1929 | 2222, +15 % | 2009, +4.1 % |
| a byte through a pipe and one back | 19190 | 21132, +10 % | 19710, +2.7 % |
| `ls -l /rc/bin`, 100 times | 0.39 s | 0.43 s | 0.42 s |
| `sort`, 100 times | 1.24 s | 1.30 s, +4.8 % | 1.28 s, +3.2 % |
| `cat` through a pipe into a file, 100 times | 2.15 s | 2.22 s, +3.3 % | 2.19 s, +1.9 % |

What is lost: when a function that calls nothing faults, its caller is only in x30, and is printed as `perhaps`. A `panic!` is always in a function that calls. The other way out is
no records at all, and then no stacks. It is still over 3 % for a bare call, so it is Graham's to confirm. The time on the board is not measured.

On the Pi 500+, 2026-12-30, 153195e with the records and without, `selftest cost` three times each: a call 211 to 238 ns against 214 to 223, a byte through a pipe and back 6502 to 6588 ns
against 6423 to 6431, a read of 8192 bytes 2215 to 2310 ns against 2212 to 2245. That is about 1 %, so the records stay.

## 93. A spin lock is offered to the next CPU in turn, but another may take it if that one doesn't come

2026-12-30, S-93. The lock was a queue that handed itself on in strict order. Under an emulator the host often doesn't run the next CPU just then, and nobody else could take a lock
that was free. With QEMU's four CPUs on one of the host's, r9 stood still.

Now the lock is one word. Whoever releases it offers it to the next CPU that waits, in a circle. After 1000 looks, some microseconds, any CPU that waits may take it. While all CPUs run,
as on the Pi, one waits for the turn under way and one of each other CPU, as before. One compare-and-swap decides who has the lock; the order is only advice.

| virt, four CPUs | the queue | the offer | whoever is first |
|---|---|---|---|
| on one CPU of the host: five `cat` and a `sed` | not done in 40 s | 0.4 to 0.5 s | 0.3 s |
| the same, 678 files made | - | 5 to 6 s | 2.1 s |
| all four want one lock all the time, for each turn | 0.18 to 0.51 us | 0.80 to 0.82 us | 0.38 to 0.50 us |
| what 99.9 % of those waits are under | 4 to 16 us | 16 us | 8 to 66 us |

`selftest cost` shows no difference beyond its noise, and with eight busy programs a typed key comes back as fast as before. Sound isn't measured, as QEMU has none for r9. The price is the third line: all that wait look at the same word. That is for a lock that is never free, which r9 has nowhere.
"Whoever is first" is simpler still, but has no bound on the Pi. The user is free to choose it, or the queue; the Pi's numbers are not known (`lock:` in the boot's output gives them).

Missed ticks count as one, and the next is always ahead of now. S-9 had them taken one after another, so that none was lost. But a tick whose handler takes longer than a period then
never lets its CPU go on. The changed lock alone cures the standstill that was seen, so only unit tests cover this part. If what follows the handler takes as long as is left of the
period, the next tick comes at once, but how much is left varies, so that doesn't last. Nothing needs them all: sleeps, alarms and timeouts go by the counter, and only the time slice counts ticks, where a late one now counts once.

## 100. The host's owner takes a name in `/srv` and `#g` from others

2026-12-31, S-109. A user who made `/srv/wsys` again and again kept the window system from starting. Now a create by the host's owner takes the place of another user's file, in one hold of the table.

- It is no new right, as the host's owner may remove any name there. But `echo 0 >/srv/x` and `ramfs -s x` of the owner's now replace a name of `ann`'s without a word. A name of the owner's own still gives `file already exists`. With `OEXCL` (M23-T2) the owner's create fails too, as it asks for that.
- Who has the old file open or mounted keeps it, with its server. A program that mounted a false server by hand isn't told.
- It isn't done where something is mounted on the name, nor where the create of a union would go to another device: then the file is opened, as before.
- Names that only the owner can make would have done it too, but each program would need such a name.

## 101. A disk from before is given to its user in one step, files closed too

2026-12-31, M20-T9. `diskfs -O user file`, and `cargo xtask give --write user file` on the host, give all files to the user, make `/adm` new and serve nothing. With `-o`, or without `--write`, they only say what they would do.

- The plan was to close the directories. The files are closed too: one that others can write, such as a script in `/bin`, is as good a way in as a directory. No mode of before meant anything, so nothing is lost but the bit itself, which `chmod` sets again.
- The new `/adm` is made as `/adm.new` and gets its name last, in one write. So once the old one is aside, a disk that was cut has no `/adm`, and the same command ends the work.
- An `/adm` that is there proves nothing. It may be an old one that the step hasn't reached, and an older r9, which serves with `-a`, lets anybody change the owners afterwards. No sign on the disk can change that. What shows that the step is done is a second look, which then says `all is done`: each file is the user's and closed, and `/adm` is just what the step makes. It goes through all inodes, so `init` can't do it at each start (T10).
- An `/adm` that is there becomes `/adm.old`, 700, as it may hold passwords. One that has only what the step itself writes is removed: that is what a cut leaves, and a second run.
- The user gets `nologin`, as there is no password yet that they could type.
- It can be done on the host because the card is in use whenever r9 runs from it. There a wrong name could hit another disk. So a device must be a whole disk that can be taken out, an SD card or one that Linux calls removable, not mounted, with the partitions of r9's card, and `--write` wants its size. The files that would be closed are counted by directory first, as some are the user's.

## 102. Memory files have owners, and a window's notes go to who uses it

2026-12-31, M20-T8.

- `ramfs` checks as the disk does. Its root is 755 and belongs to who runs it, and `init` mounts `/tmp` as before. For `none` it is 777, as nothing is `none`'s to change.
- A script in `/tmp` needs `chmod +x`, as on the disk and in Plan 9. `rc` says so.
- `consctl` takes any process number, and `wsys` sends the notes as the host's owner. It can't ask who writes, as a mount has one user for all. The first try was to send only to processes of the owner. That took `^C` from the programs of others in a window, and still let them name a process of the owner. Now the process must have a file of the window open, which `/proc` says when the note is sent. A file's number doesn't say whose it is, as any server can give the same, so `/proc/N/fd` also has the number of the connection that a file is mounted by. The kernel counts those up and never uses one again, and `wsys` compares it with that of its own files. It reads that list in pieces and looks only at lines that are whole in one, as a line put together from two reads could say what never was. Only the process that is named must have a file of the window open. Then its whole group gets the note, as `^C` must end all of a pipeline.
- A program that became another user still has the windows by the mount that it was given. It can delete one, and name any process that uses one, such as a job in the background of the owner's shell. Only a new name space ends that (T9).

## 103. A file isn't changed through a descriptor that another user's mount gave

2026-12-31, M20-T9.

- `none cmd <file` gives the command a descriptor of a file that its owner opened. The mode of the open limits reading and writing, but not a change of the file's mode, name or length: the server does that for the user of the mount. A reader's program changed all three.
- The kernel now refuses that call on a descriptor of a mounted file, unless the process has the user who made the mount, or is the host's owner's. No message of 9P changes.
- By a path it stays as before: whoever has a mount of another's in their name space does all there as that user. `none` and `login` have none.

## 104. The salt of a password comes from the clock and the keys

2026-12-31, M20-T9.

- A salt must differ from all others, and needn't be secret. r9 has no `/dev/random` yet. `passwd` takes the clock at each key press, the machine's time, its process number, the name and the list as it was, hashed together.
- The password isn't among them: that hash is quick, and somebody with the list could try passwords by it.
- When there is a source of chance it takes the place of all that, and the lists stay as they are.

## 120. `diskfs` keeps 256 blocks in memory, and writes each at once as before

2026-12-30, S-91. The server kept one block of the bitmap and read all else again for each message: 540 reads of the card to save 2.7 KB over a file, of ten different blocks. The cache
stands between the file system and the disk (`diskfs::Cache`), so nothing in the file system changed. A write goes to the disk at once and is kept only when it has succeeded. The tests run the same
changes with the cache and without, and the disk gets the same writes in the same order, up to one that fails and after it. So what a loss of power can leave is the same too.

1 MB holds the largest programs nearly whole. 16 blocks would do for the saves, and 256 also keep a program that is started again. When 256 would leave less than 512 KB of the machine's memory the server takes half, and so on down to 16 or none. The kernel ends the processes that are kept after a fault when memory runs out, and to look for room can bring that about; they are meant to give way.

Not chosen: writes that are put off, as Plan 9's servers do, which lose what was said to be saved; and to read ahead, which is looked at again with the board's figures.

## 121. What decision 152 means for a wrong clock and for a lone file

2026-12-31, S-90 and S-91. Two things that the choices in 152 left open.

- The time of the last access. The Pi has no clock of its own and starts in 1970, so a file's times often lie in the future. A last change that is later than the clock doesn't count as a change since the last access, as it would then count at each read. A last access that is more than a day off, before or after the clock, is written anew. So a file with times in the future has one write at the first read, and no more for a day.
- Unfinished files. `diskfs -r` removes one only if there is a file of the name that it was to get. Else it may be the only whole copy, and stays. The user `none` can't take the mark off, so their files don't have it.

## 150. All of 9P2000, and nothing added to it

Graham's choice, 2026-12-31. r9 is to have the whole protocol, as section 5 of Plan 9's manual has it, in
the kernel's client, in the library and in every server. What is missing, `Tauth` for one, is to be found by going
through that section and becomes M23. For now nothing is added: the rename that takes the place of a file,
which S-92 needed, isn't made.

## 151. A window goes when its program has ended and nobody uses it

Graham's choice, 2026-12-31, for S-67: the window goes when the command that it was made for has ended and nobody
has its `fb`, `mouse`, `kbd` or `cons` open. So a Doom started with `&` keeps its window, and an invisible helper keeps none.

How it is read, by the sessions and still to be confirmed by Graham: a `cons` that is open only to write doesn't count, as every command with `&`
has the console for its output, and a helper would keep the window for ever. The window is put away and not removed: it comes back, in front, when a
program that was left in it opens the screen, the mouse, the keyboard, or the console to read. It is removed when the last that has its files ends.

## 152. Cut saves are cleared up, and the last access is written less often

Graham's choices, 2026-12-31. `diskfs -r` removes a file that has 9P's mark for temporary files and a name of the
form that a replacement gives, both (S-90). The time of the last access is written only if the one that
is there is older than the last change of the file, or than a day (S-91, step 3). Decision 121 has the rule for a time that lies in the future.
