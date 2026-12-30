# M9, third part: the desktop

Status: approved by Graham on 2026-12-29; T12 to T16, T18 and T19 are done, but for the board: the timing of a menu's click, resizing, and copying text. Follows `M9-windows.md`.

Graham decided:

- The serial console keeps its shell for now. To stop it is S-60.
- This started from `spike/m14-smp`. That is in `r9-spike1` since 2026-12-29, which was merged in here and not rebased onto, as other
  branches are built on this one.
- **Menus are programs of their own, in windows**, made of what is there, and not a part of `wsys`.

Result: the Pi 500+ starts into windows, as Plan 9 does with rio. With the mouse Graham
sweeps out a new window that has `rc` in it, moves, resizes, hides and deletes windows from
a menu on the right button, types `doom` in one, and plays it in that window. When Doom
ends, the shell and its text are there again.

It is M9 and no new milestone: `PLAN.md` gives M9 "keyboard and mouse, compositor, rio-like
windows", and `M9-windows.md` left out just this, for want of USB. M10, the editor, uses
what it makes.

## What Plan 9 does

From the manual, not from rio's source: [rio(1)](https://9p.io/magic/man2html/1/rio),
[rio(4)](https://9p.io/magic/man2html/4/rio), [mouse(3)](https://9p.io/magic/man2html/3/mouse),
[init(8)](https://9p.io/magic/man2html/8/init), and the scripts of its first user,
[profile](https://plan9.io/sources/plan9/usr/glenda/lib/profile) and
[riostart](https://plan9.io/sources/plan9/usr/glenda/bin/rc/riostart).

- **Start.** `init` runs `termrc` and then the user's `lib/profile`, an `rc` script. On a
  terminal that ends in `exec rio -i riostart`. `riostart` **is just another `rc` script**: it
  has a line `window -r minx miny maxx maxy command` for each window. `init` knows nothing of
  windows.
- **The window has a terminal in it.** rio itself keeps each window's text and serves its
  `cons`; there is no terminal program. A program that draws takes over the same window.
- **Button 1** makes a window current, on top, and selects text. **Button 2** has the menu for
  text: cut, paste, snarf, plumb, send, scroll. **Button 3** has the menu for windows: New, Delete,
  Resize, Move, Hide, and the names of the hidden ones.
- **New**: press button 3 at a corner, drag to the opposite one, let go. **Resize**: click the
  window with button 3, then sweep as for New. **Move**: hold button 3 on the window and drag.
  **Delete**, **Hide**: click the window. While it waits for the click the cursor is another.
- **On a border**, button 1 or 2 moves that edge or corner, and button 3 the whole window.
- A program that opens `mouse` gets the buttons in its window, and the menu for text is off. It is
  told of a resize by a message that starts with `r` and not `m`.

## What is there

| Needed | State |
|---|---|
| Windows that overlap, without tearing, at 60 a second | done, `wsys`, T8 to T11 |
| Moving, raising, hiding, deleting, by writing to files | done |
| A program that draws on the screen runs in a window unchanged | done, `Pixels` |
| Keys and the mouse as files | done, `#i`, M13 |
| Doom, which reads `/dev/kbd` and draws with `Pixels` | done, M14 |
| Focus, a cursor, menus, resizing, text in a window | **this part** |

All of it is on `spike/m14-smp`, which has M8, M13 and M14. This work starts from there, on
`spike/m9-desktop`, and merges after it.

## Design

**`wsys` keeps the text, as rio does.** Each window has a text and pictures. It shows its text until a
program opens `fb` to write, then that program's pictures, and the text again when `fb` is
closed. That is what lets `doom`, typed in a window, run in that window.
*Against a terminal program:* it would hold the window's `fb` and stand in Doom's way.

New files in a window's directory, which is bound before `/dev`:

| File | |
|---|---|
| `cons` | reads what is typed, a line at a time, or as it comes when raw; writes add to the text |
| `consctl` | `rawon`, `rawoff`, `notegroup` |
| `kbd` | as the kernel's, for the window that is current. While nobody has it open its characters go to `cons` |
| `mouse` | as the kernel's, but the position is in the window, and `r` says that the size changed |
| `snarf` | the text that was cut or copied, one for all windows |
| `text` | all of the window's text |

- A window that stops being the current one gets a `K` with no keys. So Doom doesn't run on
  when Graham clicks elsewhere.
- **^C.** A server over 9P does not see who writes, so `notegroup` can't mean "mine". `rc` writes
  `notegroup` and its pid, to `/dev/consctl` and not to `#c/consctl` as today; the kernel's console takes it too. On ^C `wsys`
  writes `interrupt` to `/proc/<pid>/notepg`; on Delete, `hangup`. While Doom has `kbd` open ^C is a key of
  the game: it is ended by its menu or by Delete.

**Menus are programs.** `wsys` knows no menu. It knows that a button went down where a menu belongs, and runs an `rc` script
for it, `winmenu` for button 3 and `textmenu` for button 2, with the number of the window. The script is all there is to a menu:

    #!/bin/rc
    switch(`{menu New Delete Resize Move Hide `{hidden}}){
    case New
        window -r `{cat /mnt/wsys/sweep} rc -i
    case Delete
        echo delete >/mnt/wsys/`{cat /mnt/wsys/pick}/wctl
    ...
    }

- **`menu item ...`** is a user program like any other. It opens a window, draws the items with `Pixels` and the font, reads its
  `mouse`, and prints the item that the button was let go on, or nothing. Any program can use it. It remembers nothing.
- **A window for a menu**: `window -m` and the spec `new -m`. It has no border and no title, is on top, does not become the current one,
  is centred on the cursor but inside the screen, and has the mouse until it goes, wherever that is. The mouse's messages from the press on are kept
  for it, so a quick click is not lost while the program starts. If none came in 2 s they are dropped.
- **`sweep`** and **`pick`**, two files beside the windows' directories: a read of `sweep` waits until the user has swept out a rectangle, and gives `x y width height`; one of
  `pick` until a window was clicked, and gives its number. `wsys` shows the other cursor and the outline meanwhile. Another button gives up,
  and the read is then empty.
- So New, Delete and the rest are a line of `rc` each, and Graham can change a menu without building anything but the script. Cut, paste and the like are messages to
  a window's `wctl`, which the script for button 2 writes.
- *The cost:* a press starts `rc` and `menu`, perhaps 10 ms on the board, not measured. T15b counts its parts on QEMU, and T16 times
  them on the Pi. Then either texts are kept (S-61) or `menu` stays and waits.

**Processes.** `wsys` has two today, a server that never waits and one that waits for the display. It
gets three more of the second kind, which wait and tell the server, each by a file that only it can open:

- one reads the kernel's `mouse`, and one its `kbd`;
- the **starter** runs the scripts: the menus', and the one of `-i`. It keeps the user's name
  space and environment, which the server has not.

**The cursor** is drawn by `wsys`, last, as a small damage rectangle. It is one to two
frames late, up to 33 ms. The display chip could show it as a layer of its own; only if that lag can be felt.

**Resizing.** The window gets new memory. A program that holds the old goes on drawing there,
and its next `flip` fails with `window resized`. `Pixels` then takes the window again and tells the
program, which asks for the size. A program that ignores it keeps its old picture, at the top left. Doom
works out its place again. Below 320x200 it shows black and plays on. Done: what a program sees of it is in `M9-windows.md`, the mouse in decisions 57 to 60.

**Text.** The 10x20 font there is, Latin-1. The text wraps, and is laid out anew at a resize. Its
last 256 KiB are kept. Its logic is a crate without system calls, `lib/wintext`, tested on the host.

**Startup.** `init` learns no more than the variable below. The profile gets, after Plan 9's:

    if(! ~ $windows no) wsys -i winstart

and `winstart` is an `rc` script, by default in `/rc/bin`:

    #!/bin/rc
    window -r 40 60 900 600 rc -i

- `window` without a command runs `rc -i`, in `$home`.
- Before the profile starts `wsys` it binds `$home/bin/rc` before `/bin`, so a `winstart` in the home is taken
  first. On the Pi 500+ the home is in memory until M12 can write a card, so there the script to change
  is `user/archive/rc/bin/winstart`, and then the image is built again.
- Without a screen `wsys -i` says so in a line and ends, and the boot goes on. The files `/dev/fb` and `/dev/mouse` are
  there on every machine, so a script can't tell by them.
- `windows` is a boot argument that `init` puts in the environment. The checks of the gate that need the whole
  screen, as `selftest` and `screentest` do, start with `windows=no`; `desktop-check.sh` starts without.
- `halt` in a window has to end the machine too. Today only the shell that `init` started can. T16.
- **The serial console keeps its shell.** Plan 9 replaces the shell with rio; r9 leaves both. It is how the board is
  tested, and the way in when the windows fail. If `wsys` ends, the USB keyboard types there again.

**In the kernel** little changes, and nothing learns of windows:

- `NTAG` is 32: a mount has at most 32 requests unanswered. Every window has a read of `cons` waiting, or of `kbd` and
  `mouse`, and a flip. **Ten windows could stop all of them**, flips too. It has to be over 100, and a request that waits must never keep out
  the one that ends the wait. T12.
- `NPROC` is 64. A machine with windows has about 15, each shell is one more, Doom three. Enough for now, since the ended
  self-tests no longer hold 16 of them (S-62).

## Briefs

**T12. The kernel.** `port/src/devmnt.rs`: raise what a mount can have unanswered (`NTAG`, 32) to well over 100, with the reason in the doc comment. Look at what else has
the limit in it: memory for each mount, a linear search in a hot path, the flush of a request that was interrupted, `winfs`'s `NWAITING` and its comment.
A flush, a clunk and a kill must work when every ordinary place is taken. `port/src/cons.rs`: `notegroup N` sets the group of process N, which must exist; without a number as today.
`rc` writes it with its pid to `/dev/consctl`. Not to `#c/consctl`, as a window has its own. Host tests, `selftest`, stress.

**T13. Mouse and keys.** `lib/winfs`: a private tree like `frame`'s, with the files that `wsys`'s two new processes write what they read of `/dev/mouse` and `/dev/kbd` to.
The cursor, an arrow of our own drawing with an outline; the current window, whose frame is the bright one, apart from which is on top; a press of button 1 in another makes it current and raises
it, and is not passed on. A window's `mouse` and `kbd`, with the messages, the queues and the one opener of `port/src/devinput.rs`; the position is in the window. From a press to the last release the mouse belongs to the window
it began in. `K` without keys for the window that is left, and a `K` with those that are down for the one that comes. A window that goes, is hidden or made while buttons or keys are down. `user/wsys`: the
two processes; without a mouse or a keyboard, or when another program has them, windows work as before; when `wsys` ends or is killed both files are free. Not menus, not text, not `cons`.
Host tests against the slow way of drawing, with random events; a check on QEMU that a click raises a window and that a program in a window gets its keys. Stress.

**T14. Text.** `lib/wintext`, a crate without system calls: the text of a window as lines that wrap, its end 256 KiB, what is typed and not yet read, the place of the
view. It gives what changed as rectangles, so one character doesn't draw a window anew. `lib/winfs`: a window shows its text until `fb` is opened to write, and again when it is closed. `cons`: a write
adds text, in Latin-1 from UTF-8, with a character cut in two between writes; a read waits for a line, or for anything when raw; ^D ends a read, backspace, ^U and ^W edit as the
kernel's console does; what is typed before a program reads is kept. `consctl` with `rawon`, `rawoff` and `notegroup N`; raw ends when it is closed. While nobody has `kbd` open its characters go to `cons`. The view follows the end;
the wheel scrolls it, unless a program has `mouse` open. ^C and Delete send their notes by `/proc/<pid>/notepg`, from a process that may wait and not from the server. `window` without a command runs `rc -i`.
A program that prints without end must not hold up input: input is answered first, and the text taken for a frame is limited. Any bytes at all may be written to `cons`: fuzz it.
Checks on QEMU: commands typed in a window, ^C ends `cat` and not the shell, one window moves while `cat /dev/zero` runs in another. Not selection, not `snarf`, not a scroll bar.

**T15a. What menus need of `wsys`.** `new -m`: no border, no title, always on top, not the current window, centred on the cursor and inside the screen, and it has the mouse until it goes. `sweep` and `pick` as designed: one
reader each, another button gives up with an empty read, and a flush of the read ends the sweep. The other cursor and the outline meanwhile. The starter: a process with the user's name space and environment that runs
`winmenu N` or `textmenu N` when button 3 or 2 goes down over no program that has `mouse` open; `N` is the window's number, or nothing over the background. One menu at a time. Messages from the press on are kept for the menu, 2 s at the most, and a
program that never comes, that dies, or that has no script leaves the mouse as it was. A border moved: button 1 and 2 are for T18, button 3 moves the window. `hidden`, a file with the names of the hidden windows.
Host tests for each, and a test script in place of `winmenu`, which T15b writes. Not `menu`, not the real scripts.

T14 and T15a both change `lib/winfs/src/server.rs`: each puts what is its own in a module of its own, and T14 merges first.

**T15b. The menus.** `user/menu`: `menu item ...` opens a popup with `window -m`'s spec, as large as its items need, draws them with `Pixels` and `lib/font`, shows the one under the mouse, and prints the one
that the button is let go on. Let go beside it, or the window gone, it prints nothing and ends well. **A button let go before the items were on the screen chooses nothing**: the menu then stays, and a click chooses. So a quick
click never picks what nobody has seen. An item may hold blanks and any byte; too many for the screen are cut, and that is said on descriptor 2. It is in `CORE` in `xtask/src/main.rs`.
`user/archive/rc/bin/winmenu`: New (`sweep`, then `window -r ... &`), Move, Delete, Hide, and the hidden windows, which come back by their number and not by a name that may be there twice. Each asks with `pick` where it needs a window. An
answer that is empty does nothing. The scripts end when they have done it, and leave no process. Checks: the program's logic on the host; each entry by QEMU's mouse in `desktop-check.sh`, with a screenshot; the time from the press to
the menu in parts (fork, read, window, first picture) is printed and not checked, for S-61.

**T16. Startup.** As designed under "Startup", on top of M15-T1, which gave `init` `add_disk` and the root `/lib`: the boot argument `windows`, the profile's two lines, `wsys -i winstart`, `winstart`. `window` returns once its window is there and its
command runs, as Plan 9's does, and with `-w` waits as today, for the checks. `halt` in a window ends the machine as it does in the first shell: all processes ended, disks unmounted, no memory lost. The serial shell stays, and works when `wsys` could not
start, has ended or was killed. Without a screen the boot goes on. With a card `wsys` is on the card, so it is started after that is mounted. The gate's checks that need the whole screen start with `windows=no`; `desktop-check.sh` starts without it.

## Not in this part

- Changing text that a program wrote, or that is not at the end: M10's editor needs that, and brings it here.
- plumb, a window's working directory, `wctl`'s blocking read, `-k`, other fonts, and characters beyond Latin-1.
- A picture behind the windows. Transparency.
- Two programs with sound at once: the second Doom has none.

## Steps

| Step | What | Needs | Pi | Done when |
|---|---|---|---|---|
| **done** T12 | The kernel: more waiting requests, `notegroup` with a pid | | no | 200 reads wait on one mount and another request is still answered; stress passes |
| **done** T13 | Mouse and keys: the cursor, the current window, raising by a click, `mouse` and `kbd` of a window | | no | Host tests play events and compare pictures with ones drawn the slow way; on QEMU a click raises a window |
| T14 | Text: `lib/wintext`, `cons`, `consctl`, raw, ^C, scrolling | T12, T13 | no | `window rc -i` runs commands typed on QEMU's keyboard; ^C ends `cat` and not the shell |
| T14b | ^C drops all that was typed and not read; the title names the program that runs | T14 | yes, by eye | Host tests, and `desktop-check.sh` for both |
| T15a | In `wsys`: `new -m`, `sweep`, `pick`, the starter, and borders that move the window | T13 | no | Host tests, a quick click and a program that never comes among them |
| T15b | `menu`, and `winmenu`: New, Move, Delete, Hide, the hidden ones | T14, T15a | no | Each is done by the mouse on QEMU, and the screenshot is right |
| T16 | Startup: `-i`, `winstart`, the profile, `windows=no`, `halt` | T14, T15b | yes, by eye | The Pi starts into a window with `rc`, and New makes another. The parts of a menu's click are timed |
| T17 | Doom from the shell in a window | T16 | yes, by hand | Typed, played with sound, quit, and the text is there again; two windows with Doom, one deleted |
| T18 | Resize: a line in `winmenu`, by a border, and a double click on the title, which fills the screen or goes back to the old size and place; `Pixels`, Doom, `fbtext`, `fbflip` | T15b | yes, by hand | A window of text is wrapped anew; Doom's is resized in play and goes on |
| T19 | `textmenu` and the scroll bar: select, cut, paste, snarf, send, scroll; the file `text`; `m x y` written to a window's `mouse` moves the pointer there, for acme (`mouse` is 0444 until then; `spike/acme-check.sh` has to allow for the move, and the acme session changes it when told) | T14, T15b | yes, by hand | A command is copied from one window and run in another |
| T20 | On the Pi: measure, and Graham uses it | all | yes, by hand | Below |

T12 and T13 go side by side, then T14 and T15a, then T15b, and T18 and T19 later. **Graham can use it from T16**, and play
Doom in a window from T17.

**T20 is done, and M9 with it, when** on the Pi 500+, from power on and without the serial cable: a window with `rc` is there;
Graham sweeps out another, types `doom` in it and plays with sound; moves and resizes it while it runs; hides it and brings it back; uses
a shell in the first window meanwhile; quits Doom and has the shell again. Doom keeps the 35 tics a second, `audiostat` counts no more gaps than it does without windows, and nothing tears.

## Testing

- `lib/winfs` and `lib/wintext` have no system calls, so sweeping, picking, focus and text are tested on the host with
  recorded events. Whatever a program writes to `cons` is untrusted: both are fuzzed.
- `spike/desktop-check.sh` joins the gate, for `virt`: QEMU's monitor moves the mouse, presses its buttons and types; a
  screenshot and the files of the windows say what came of it. It waits for states, never for a time.
- Doom in a window is an option of `spike/doom-check.sh`, as its data is not in the gate.
- Opus implements, another Opus agent reviews. T12 and the processes of T13 get stress runs.

## To try on the Pi

What waits for Graham and the board, to be done in one go:

- The pointer: is it large enough at 1920x1080, does it lag, is a middle button there and easy to press?
- A shell in a window: typing, ^C, the wheel, a program that prints without end while a window is moved.
- The menu on the right button: does it come at once? The parts of its time are printed there (S-61).
- Starting into windows, New, Move, Delete, Hide and back, and `halt` in a window.
- Doom in a window with sound, two of them, one deleted. `audiostat` before and after.
- Resizing: by an edge and a corner with the left button, by Resize in the menu, and two clicks on the title and back. Is an edge easy to hit, and are
  500 ms and less than 4 pixels right for the two clicks? The 4 pixels beside a border also take presses of the left and the middle button that are meant for the
  picture of the window next to it: is that a nuisance? Doom while it is resized, and below 320x200.
- Text: select with the left button and by two clicks, Snarf and Paste from one window to another, Send. The wheel pressed as the middle button, or Shift and the right one.
  Is the scroll bar wide enough at 1920x1080?
- 11 boots and `selftest crowd`, as for M8.

Seen by Graham on the Pi 500+, 2026-12-29, with T14 (952b745) and windows opened from the serial shell:

- The pointer has a good size and doesn't lag. Typing, ^C, and scrolling with the wheel work.
- Doom works in a window with good sound. **Two at once are a little sluggish.** Measured on the board at ff8bc67, `-timedemo demo3`, one run
  each: 58.2 pictures a second in a window of 640x400, 58.2 in one of 1000x700, and both at once 48.5 (the small one) and 58.1. The game needs
  35, so the rate alone doesn't explain it. T17 measures the gaps between pictures, and between a key and its picture, in play.
- Lines typed while `cat /dev/zero` ran went to `rc` after ^C. ^C is to drop them: T14b.
- The title is to show the program that runs, such as `doom`, and not only `rc`: T14b.
- Moving, resizing and the menu are missed: T15a, T18 and T15b.
- Graham wants a double click on a title to switch between the full screen and the old size: T18. The title stays in sight, since it is
  what is clicked to go back.

Seen by Graham on the Pi 500+, 2026-12-29, 22:33 to 22:44, with starting into windows, the menus and acme (spike/m10-acme 136c723, which has 72b19a1):

- It came up with one window and the serial shell. "right click works now, the menu shows up", "new, move and hide all work". Delete works too.
- "acme -l, doom and ctrl+c all work": they had been asked to look at the title with Doom, and for a line typed before ^C that must not run.
- Not tried: moving by the border, and `halt` in a window. Not timed: the parts of a menu's click (S-61).
- Nothing wrong on the console. Its log is in `target/kept/board-acme` of the `r9-spike1` worktree.

## Risks

| Risk | What shows it | Then |
|---|---|---|
| A menu comes late | T15b, T16 | The times of its parts decide: S-61, or `menu` stays and waits for the next press |
| The cursor lags | Graham, at T16 | The display chip's own layer |
| `wsys` is one process for all text, input and pictures; a program that prints without end could hold up the mouse | T14: `cat /dev/zero` in one window while another is moved | Answer input first, and limit the text taken for a frame |
| The board's mouse has no button in the middle, or it is a wheel that is hard to press | T16 | Shift and the right button, as in `mouse(3)` |
| `wsys` ends and takes all windows with it | | The profile's line starts it again from the serial console; the shells in windows end |
| Doom drops tics while text scrolls elsewhere | T17 | Measure as in T11; the run queue already prefers who sleeps |
