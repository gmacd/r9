# M9, second part: windows

Status: approved and done, T8 to T11, 2026-12-28. Follows T1 to T7 of `M9.md`.

Result: several programs draw at once, each in its own window, without tearing.
Windows overlap, and are moved and raised by writing to files, from the serial console
for now. Programs that draw on `/dev/fb` today run in a window unchanged.

Not in this part: mouse, keyboard, menus, resizing, and a shell in a window. They need
input, which on the Pi needs USB.

## The idea

**A window is a small screen.** It has the same two files as the kernel's screen,
`fb` and `fbctl`, with the same messages, `double` and `flip`. A window's directory is
bound before `/dev`, so a program in it opens `/dev/fb` and draws in the window.
Plan 9's rio does this with `cons` and `mouse`.

`wsys`, a user program, owns the real `/dev/fb`. It serves the windows over 9P, and
copies their pictures into the screen's hidden buffer. The kernel gets nothing that
knows about windows.

## Files

`wsys` posts `/srv/wsys`. What a mount of it shows depends on its spec:

| Spec | Tree |
|---|---|
| none | a directory for each window, by number, for a control program or a script. Mounted on `/mnt`, the third window is moved by `echo move 100 100 >/mnt/3/wctl` |
| `new [-m] [-p press] [-r x y width height] [-l label]` | makes a window, and shows its directory. With `-m` it is a popup, for a menu: see below |

Beside the windows' directories the first has four files:

| File | A read gives |
|---|---|
| `sweep` | `x y width height` of the rectangle that the user draws with the right button, once that is done |
| `pick` | the number of the window that the user clicks with the right button |
| `drag` | the number of the window that the user moves with the right button, which goes down on any part of it, once that is done |
| `hidden` | the number and the label of each hidden window, on a line |

- `sweep`, `pick` and `drag` have one reader each. An open gives one answer, and then the end of the file. Another button gives up: the answer is empty.
- A **popup** has no border, is above all others and all on the screen, and has the mouse until it goes, but never the keys. Its middle is where the press was
  that it is for, or where the mouse is. Of `-r` only the size counts. There is one at a time. Its `wctl` takes only `delete`. A press beside it removes it and, as `delete`, sends `hangup` to its program. Its text is never shown, and until the program's first `flip` or write to `fb`
  nothing of it is on the screen, though it has the mouse. When the program closes `fb` it is not seen either.
- `-p` is the number of the press that a popup is for, which the script has in the variable `wsyspress`. `window -m` passes it on. While a press is kept for a popup, one
  with another number is refused, and one without a number takes the press. A popup is also refused while a question waits that dropped its press.

A window's directory:

| File | Read | Write |
|---|---|---|
| `fb` | the pixels | the pixels; they show in the next frame |
| `fbctl` | `width height pitch x8r8g8b8 start` | `double`, `flip`, `flip x y width height` |
| `fbmem` | the path of a segment with both pictures | |
| `label` | the title | sets it |
| `wctl` | `x y width height visible` or `hidden`, and ` current` for the window with the keys | `move x y`, `resize x y width height`, `top`, `bottom`, `current`, `hide`, `unhide`, `delete`; for the text `cut`, `snarf`, `paste`, `send`, `scroll` |
| `mouse` | as the kernel's, for this window (T13) | `m x y` puts the mouse there (T19) |
| `kbd` | as the kernel's, for this window (T13) | |
| `cons` | what is typed while nobody has `kbd` open (T14) | adds to the window's text |
| `consctl` | | `rawon`, `rawoff`, `notegroup pid` |
| `text` | all of the window's text, as it was at the open | |
| `snarf` | what was cut or copied last, in any window | replaces it, once the file is closed |

- `flip` with a rectangle says which part changed since the picture that is shown. The
  kernel's `fbctl` takes it too, and flips everything. `flip` alone means all of it.
- The window goes when the mount that made it does, so also when its programs end or
  are killed. After `delete` its files fail, and a program in it that opens `/dev/fb`
  again finds no screen: `window` puts `/dev/null` over the files of the screen behind.
- `window [-r ...] [-l label] cmd args` makes a window and runs a command in it: a
  copy of the name space, the mount, an `exec`.

## Pixels

Each window has a segment of `#g` with two pictures, as the screen has. A program draws
in the hidden one, and `wsys` only ever reads the one shown, so a window never shows
half a drawing.

- `libr9::screen::Pixels` attaches `/dev/fb`. In a window that fails, since a file
  served over 9P has no memory, so it attaches the path in `/dev/fbmem`. If that fails
  too, as on another machine, it draws in its own memory and writes the changed rows
  to `fb`. Programs see no difference.
- A segment serves one opening of `fb`. When that is closed the window gets a new one,
  all black, so the next program sees nothing of the last one, which can't draw in it either. One
  that opens `fb` again after another size of the window has its picture copied.
- The text of the window stays until the first write to `fb` or the first flip. A program that
  only draws in the segment, and never says so, is not seen.
- `wsys` removes the segment's name at `double`, when the program has attached it. Until
  then another program could open it.

## When a window gets another size

By `resize x y width height` in `wctl`, by an edge, or by two clicks on the title. Each side is 8 pixels at least and 4096 at most, and both
pictures take 64 MiB at most. A `resize` to the size there is only moves the window, as `move` does.

`wsys` gives the window new memory, with as much of the shown picture as fits at the top left and black beside it. What was opened before is
of the old size for good, and what is opened after is of the new one:

| Opened before | After the resize |
|---|---|
| `fb` | every read and write fails with `window resized` |
| `fbctl` | `double` and `flip` fail with `window resized`; a read gives the new size |
| the memory of `fbmem`, attached | still the program's: it can read and write it, and nobody sees that. `wsys` has let go of it, so it is freed when the program detaches it or ends |
| `mouse` | stays open. The next message starts with `r` in place of `m`, and is the same otherwise |
| `cons`, `kbd`, `wctl`, `label` | as before. The text is wrapped anew |

**What a program does.** One that uses `Pixels`:

1. Open `/dev/mouse`, and then `Pixels::open()`. In this order no resize is missed.
2. Lay out and draw by `pixels.screen()`, and `flip()`.
3. `Ok(Flipped::Resized)` means that this picture was of the old size and is not shown. `Pixels` has taken the window again by then. Go to 2 and
   draw everything, twice, as neither of the two new pictures is known.
4. When a message of the mouse has `input::says_resized`, draw and `flip()`, which then says `Resized` if no flip did before. `Pointer::parse`
   takes the message as any other: it says where the mouse is, and has a press in it if one was next.

Nothing else is needed: no size is in the message, and `Pixels` has no call for it.

**A read that sleeps.** A read of `mouse` that waits is answered with the `r` message at once, wherever the mouse is, also when the window is hidden or not the current one. It is one
message however many resizes there were. Only one that has `mouse` open is told. A read of `kbd` or `cons` is not, so a program with a process
for each has the one that reads the mouse tell the other.

**The old mapping** must be given up and the new `fbmem` attached; `Pixels` does both. Until then drawing in the old one does nothing and does no harm. Its size
is the old one, so no address goes away under a program that is in the middle of a picture.

**A `flip` of the old size** changes nothing on the screen, and is told by its error. One that was on its way before the resize is answered as shown.

**Without `Pixels`**: on `window resized` open `fb` again, then `fbctl`, read the size, then `fbmem`, attach, `double`. If that says `window resized` too, start again. `fb` can be
opened while the old one is still open, so the window doesn't show its text in between.

**Who may open `fb` anew**: while the old one is open, only one of the same attach, which is the same mount: the program itself and whoever shares its name space or a copy of it.
Any other gets `file in use`, as before the resize. `wsys` can't tell two programs of one mount apart, so of those the first to open `fb` after a resize has the window,
and the other's `Pixels::flip` fails with `file in use`. So don't run two programs that draw in one window: before a resize the second is refused, after it either may be.

**After `delete`** the files fail with `window is gone`, those opened before a resize too, and a read of `mouse` that waits ends with that. `wsys` keeps no memory for the window, so
a program may go on for as long as it likes, and what it has attached goes with it. `Pixels::flip` gives an error then, never `Resized`.

A program that ignores all this keeps its old picture at the top left. Popups can't be resized.

## `snarf`, for a program with a buffer of its own

One text for all windows, 512 KiB at most, in each window's directory as `/dev/snarf`.

- **Copy or cut:** open `/dev/snarf` with `OWRITE | OTRUNC`, write all pieces one after the other, close. The others see the new text at the close, all at once.
  Without `OTRUNC` a first write at offset 0 replaces the text too, and one at its end adds to it.
- **Paste:** open, read to the end, close. A reader gets the text as it was at its open, whatever is written meanwhile.
- A write beyond the limit fails with `too much text for snarf`, and the write is then as if it had not been; what was written before it still counts at the close.
- 16 openings of `snarf` and `text` at once, in all windows together. Any more fail, so don't keep the file open.
- Any bytes may be in it. Who types what it holds must not take a control character for a key.

`acme` reads it at each Paste and writes it at each Cut and Snarf, and keeps its own buffer for when there is no such file.

## A program that moves the mouse

`m x y` written to `mouse`, in pixels of the window. It has to be the current window, with the place in it, on the screen and with no other window above, and no menu,
question or hold may have the mouse. The file can be opened to write also while another has it open to read.

- The write is answered at once. The reader's **next message then has the new place**, with the buttons as they are, as if the user had moved the mouse. It has none if the mouse was there.
- The user's next move goes on from there, since the kernel's mouse is what is moved: `A x y` written to `#i/mousein`, which leaves the buttons.
- Four moves at most after each key and each press or release of a button. A program that moved it again and again would keep the user from the other windows.

## The width of a text

The scroll bar takes the first column, 10 pixels, of a window that shows its text and is 40 pixels wide or more. So 440 pixels have 43 columns of text and not 44. `fbctl` gives the
same size as before: where a program draws there is no bar.

## Frames

`wsys` is two processes, because a flip waits for the display and 9P must not:

- The **server** answers 9P and composes. It is one loop, with no locks.
- The **shower** flips. It is a client of the server like any other, with a file
  `frame` that only it can open. A read of `frame` is answered when the hidden buffer
  holds something new. That file is in the tree of a spec of its own, `private`, with those that input comes by (T13). It then
  writes `flip` to the real `fbctl`, writes `shown` to `frame`, sleeps about 4 ms, and
  reads again.

A program's `flip` is answered when its picture is on the screen, which paces it. The
sleep lets every program that woke at the last frame draw before the next is composed.
Otherwise the first to flip would leave the others a frame behind, at 30 a second.

When nothing changes nothing runs. A display without a frame signal returns from a
flip at once, so the shower keeps frames at least 16 ms apart.

Composing works on what changed:
- Damage is a short list of rectangles, joined when it is full. The hidden buffer is two
  frames old, so a frame draws its own damage and the one's before.
- For each rectangle, windows are copied from the lowest to the highest, starting at the
  highest one that covers it all. The rest is background.
- The hidden buffer is only written, never read, because it is uncached.
- A window has a border and a title in the 10x20 font. The top one's is brighter.

## Kernel changes

1. **More attachments.** Done: a process has up to 40, for `wsys` one for each window and
   one for the screen. They are a list in the heap, apart from the program's own
   segments, and `umem` checks an address in place, under the process table's lock.
2. **`fbctl` takes `flip x y width height`.** Done.

Windows are opaque in this part. Programs have vectors (decision 22), so blending and
smooth text can follow.

## What goes wrong, and then what

| Event | Result |
|---|---|
| A program is killed or faults | Its window goes. The others don't notice |
| A program never flips, or writes nonsense in its segment | Only its own window shows it |
| `wsys` dies | Every window's files fail and `/dev/fb` is free. A new `wsys` starts empty, and replaces the dead one's `/srv/wsys` |
| ^C at the shell that started `wsys` | Nothing: it has a note group of its own |
| `wsys` runs in a window of another machine | It does not start: both its processes need the screen's memory |
| The display does not flip in 100 ms | `wsys` ends, and all windows with it. Not seen so far |
| There is no memory for a window | The mount fails |
| 32 requests wait at once | The kernel sends no more, not even the shower's `shown`, which is what answers flips. So a window has one flip waiting at most, and there are 24 windows at most |

Limits: 24 windows. A full-screen window at 1920x1080 takes 16.6 MB.

## What could spoil it

- **Copying is not measured.** Filling the screen takes 1.7 ms on the Pi. Copying it
  from cached memory should take a few, of the 16.7 in a frame. T11 measures it.
- **One CPU, no priorities.** This plan took one busy program for bearable. It was not:
  each process a frame goes through waited behind it. See "Measured".
- **The 4 ms** hold: every case below has all its frames.
- **`#g` is open to all.** Good enough for one user. `#f` is too, so any program can
  still flip the real screen.
- **A window from another machine** gives a path in `fbmem` that could be that of a
  segment here. To be settled when there is a network.

## Choices

- **Windows as files that look like the screen**, not a protocol of their own. Every
  program that draws works in and out of a window. *Against:* they can't be resized
  without the program's help. Resizing comes with input, as a message to read.
- **Pixels, not drawing commands**, as `PLAN.md` says. Plan 9's `/dev/draw` needs far
  less data over a network, but puts drawing in the server. It can be added as a file.
- **`wsys` composes everything.** The Pi's display hardware could show windows as layers
  and copy nothing. *Against:* it has a limit on layers, QEMU has none, and the copy
  should be fast enough. Worth another look if T11 says otherwise.
- **Two processes and 9P between them**, not threads: r9 has no shared-memory threads,
  and a 9P file needs nothing new.
- **A frame late rather than torn.** A change shows one to two frames after the flip.

## Measured

On the Pi 500+ at 1920x1080, 2026-12-28, 300 frames of `fbflip` in each window:

| Windows | Composing a frame, mean | Frames a second |
|---|---|---|
| One, 960x540 | 0.5 ms | 60 |
| Two, 960x540 | 2.6 ms | 60 |
| One, 1920x1080 | 1.9 ms | 60 |
| Two, 1920x1080 | 6.9 ms | 60 |
| Two, 960x540, and a third that moves | 4.3 to 5.0 ms | 60 |
| Two, 960x540, and one busy program | 2.6 ms | 60; 10 and 15 before |
| Two, 960x540, and two busy programs | 2.6 ms | 60; 7.5 before |

Ten busy programs change nothing either.
By eye, nothing tears, and a window that moves leaves nothing behind.

The busy ones are why the run queue is in two parts: a process that has slept since it
last used up a slice goes ahead of those that have not, and cuts their slices short. When
those got less than 10 ms between them for 100 ms, one of them goes ahead for a whole
slice. A slice is two ticks. A busy one that is cut short stays the first until it has run
for 10 ms, so that they share evenly.

## Steps

| Step | What | Needs | Pi | Done when |
|---|---|---|---|---|
| T8 | The two kernel changes | | no | 40 segments attach; stress passes, as it touches `umem` |
| T9 | `wsys`'s logic as a crate without system calls, like `memfs`: windows, damage, composing, the 9P tree | | no | Host tests compare composed pictures with ones drawn the slow way, for random windows and damage |
| T10 | `wsys`, `window`, and `Pixels` in a window | T8, T9 | no | `screentest`, `fbtext` and `fbflip` run at once in windows on QEMU, and a screenshot matches |
| T11 | On the Pi: measure and tune | T10 | yes, by eye | Two `fbflip`s hold 60 a second, and nothing tears while a window moves |

T8 and T9 can go in either order. T8 changes `umem.rs` and `segment.rs`.

Later: USB input, then a cursor, moving with the mouse, resizing, `cons` in each window
for a shell, and booting to windows.
