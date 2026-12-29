# M9, third part: the desktop

Status: planned 2026-12-29, waits for Graham's approval. Follows `M9-windows.md`.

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
  text: cut, paste, snarf, plumb, send, scroll. **Button 3** has the menu for windows: New, Resize,
  Move, Delete, Hide, and the names of the hidden ones.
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

**Processes.** `wsys` has two today, a server that never waits and one that waits for the display. It
gets three more of the second kind, which wait and tell the server, each by a file that only it can open:

- one reads the kernel's `mouse`, and one its `kbd`;
- the **starter** runs `window` for the menu's New, and the script of `-i`. It keeps the user's name
  space and environment, which the server has not.

**The cursor** is drawn by `wsys`, last, as a small damage rectangle. It is one to two
frames late, up to 33 ms. The display chip could show it as a layer of its own; only if that lag can be felt.

**Resizing.** The window gets new memory. A program that holds the old goes on drawing there,
and its next `flip` fails with `window resized`. `Pixels` then takes the window again and tells the
program, which asks for the size. A program that ignores it keeps its old picture, at the top left. Doom
works out its place again. Below 320x200 it shows black and plays on.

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
- `NPROC` is 64. A machine with windows has about 15, each shell is one more, Doom three. Enough for now.

## Not in this part

- Changing text that a program wrote, or that is not at the end: M10's editor needs that, and brings it here.
- plumb, a window's working directory, `wctl`'s blocking read, `-k`, other fonts, and characters beyond Latin-1.
- A picture behind the windows. Transparency.
- Two programs with sound at once: the second Doom has none.

## Steps

| Step | What | Needs | Pi | Done when |
|---|---|---|---|---|
| T12 | The kernel: more waiting requests, `notegroup` with a pid | | no | 200 reads wait on one mount and another request is still answered; stress passes |
| T13 | Mouse and keys: the cursor, the current window, raising by a click, `mouse` and `kbd` of a window | | no | Host tests play events and compare pictures with ones drawn the slow way; on QEMU a click raises a window |
| T14 | Text: `lib/wintext`, `cons`, `consctl`, raw, ^C, scrolling | T12, T13 | no | `window rc -i` runs commands typed on QEMU's keyboard; ^C ends `cat` and not the shell |
| T15 | The right button: New, Move, Delete, Hide, the hidden ones, and borders that move the window | T13 | no | Each is done by the mouse on QEMU, and the screenshot is right |
| T16 | Startup: the starter, `-i`, `winstart`, the profile, `windows=no`, `halt` | T14, T15 | yes, by eye | The Pi starts into a window with `rc`, and New makes another |
| T17 | Doom from the shell in a window | T16 | yes, by hand | Typed, played with sound, quit, and the text is there again; two windows with Doom, one deleted |
| T18 | Resize: from the menu and by a border; `Pixels`, Doom, `fbtext`, `fbflip` | T15 | yes, by hand | A window of text is wrapped anew; Doom's is resized in play and goes on |
| T19 | The middle button and the scroll bar: select, cut, paste, snarf, send, scroll | T14, T15 | yes, by hand | A command is copied from one window and run in another |
| T20 | On the Pi: measure, and Graham uses it | all | yes, by hand | Below |

T12 and T13 go side by side, then T14 and T15, then T18 and T19. **Graham can use it from T16**, and play
Doom in a window from T17.

**T20 is done, and M9 with it, when** on the Pi 500+, from power on and without the serial cable: a window with `rc` is there;
Graham sweeps out another, types `doom` in it and plays with sound; moves and resizes it while it runs; hides it and brings it back; uses
a shell in the first window meanwhile; quits Doom and has the shell again. Doom keeps the 35 tics a second, `audiostat` counts no more gaps than it does without windows, and nothing tears.

## Testing

- `lib/winfs` and `lib/wintext` have no system calls, so the menu, sweeping, focus and text are tested on the host with
  recorded events. Whatever a program writes to `cons` is untrusted: both are fuzzed.
- `spike/desktop-check.sh` joins the gate, for `virt`: QEMU's monitor moves the mouse, presses its buttons and types; a
  screenshot and the files of the windows say what came of it. It waits for states, never for a time.
- Doom in a window is an option of `spike/doom-check.sh`, as its data is not in the gate.
- Opus implements, another Opus agent reviews. T12 and the processes of T13 get stress runs.

## Risks

| Risk | What shows it | Then |
|---|---|---|
| The cursor lags | Graham, at T16 | The display chip's own layer |
| `wsys` is one process for all text, input and pictures; a program that prints without end could hold up the mouse | T14: `cat /dev/zero` in one window while another is moved | Answer input first, and limit the text taken for a frame |
| The board's mouse has no button in the middle, or it is a wheel that is hard to press | T16 | Shift and the right button, as in `mouse(3)` |
| `wsys` ends and takes all windows with it | | The profile's line starts it again from the serial console; the shells in windows end |
| Doom drops tics while text scrolls elsewhere | T17 | Measure as in T11; the run queue already prefers who sleeps |
