# acme(4): the files of the editor, as the manual says

From the Plan 9 4th edition manual, page acme(4), fetched from
`9p.io/magic/man2html/4/acme` on 2026-12-30 and paraphrased. Never from
acme's source. Where the page is silent this file says so, and what r9
chose is in the module docs of `lib/acme/src/server.rs`, `control.rs`
and `events.rs`.

## Where they are

A command that runs under acme has the directory at `/mnt/acme`, also bound
to `/mnt/wsys`, and in `/dev`. All commands see the same files: there is no
`/dev/cons` for each window, as rio(1) has it.

## The shared files

| File | What the page says |
|---|---|
| `acme` | a directory for `win` to mount on; acme itself has no use for it |
| `cons` | standard output and error of all commands; input is `/dev/null`. Text goes to `dir/+Errors`, `dir` being where the command was run. The window is made when text is written, not before |
| `consctl` | empty, can't be written; there for compatibility |
| `index` | a line for each window, below |
| `label` | empty; can be written without effect |
| `new` | like a numbered directory; accessing any file in it makes a window |

A line of `index`: 5 decimal numbers, each in 11 characters and a blank,
then the tag up to a newline if it has one. So the name begins at character
5x12.

1. the window's ID
2. characters in the tag
3. characters in the body
4. 1 for a directory, else 0
5. 1 if modified, else 0

Of several zeroxed windows of a file only the most recently used is there.

IDs are given in sequence. The `ID` command says one, as do `ctl` and
`index`.

## The files of a window

| File | What the page says |
|---|---|
| `addr` | written: any address that button 3 takes, without the first colon, compound ones too. Read: the two character offsets, each in 11 characters and a blank. It has no effect on the user's selection |
| `body` | read at any byte offset; a write is always appended, whatever its offset |
| `ctl` | read: the five numbers of `index`, then the window's width in pixels, the font's name, and a tab's width in pixels. Written: messages, below |
| `data` | the text at `addr`, whatever the file offset. A write replaces the addressed text, and must have whole characters only; the address is then the null string after it. A read gives as many whole characters as the count allows from the start of the address, whatever its end; the address is then the null string after them |
| `xdata` | as `data`, but a read stops at the end of the address |
| `errors` | a write is appended to `dir/+Errors`, `dir` being that in the tag; the window is made when text is written |
| `event` | below |
| `tag` | read at any byte offset; a write is always appended |

## Messages of `ctl`

Each ends with a newline, and one write may have several.

| Message | What |
|---|---|
| `addr=dot` | the address is the user's selection |
| `dot=addr` | the user's selection is the address |
| `limit=addr` | searches in addresses are only in the present address from now on. When `ctl` is first opened they are in the whole file |
| `clean`, `dirty` | mark the window as if just written, or the opposite |
| `cleartag` | remove what is after the bar in the tag |
| `del`, `delete` | as the commands `Del` and `Delete` |
| `get`, `put` | as `Get` and `Put` without arguments; they take none |
| `dump command` | the command that makes the window again from a dump |
| `dumpdir directory` | where to run that |
| `mark`, `nomark` | each change of the body is undone by itself, which is usual, or a set of them by one `Undo` |
| `menu`, `nomenu` | whether `Undo`, `Redo` and `Put` are kept in the tag's left half. `menu` is the default for files, `nomenu` for directories and error windows |
| `name name` | the name of the window |
| `scroll`, `noscroll` | whether a write to `body` brings the new text in sight; `scroll` is the default |
| `show` | at least some of the selection is in sight |

## `event`

While it is open, changes happen as ever and are reported too. What buttons
2 and 3 do, but for the chords of Cut and Paste, has no effect: the program
is to act on it.

A message: origin, type, four decimal numbers each ended by a blank, text
that is optional, a newline. The numbers are the start and end of the action
in characters, a flag, and the count of characters in the text, which may
itself have newlines.

| Origin | Cause |
|---|---|
| `E` | a write to `body` or `tag` |
| `F` | another of the window's files |
| `K` | the keyboard |
| `M` | the mouse |

| Type (body, tag) | What |
|---|---|
| `D`, `d` | text deleted; never has the text |
| `I`, `i` | text inserted |
| `L`, `l` | button 3 |
| `X`, `x` | button 2 |

Text of less than 256 characters is in the message. Longer text is left out
and the fourth number is 0.

The flag is 0 for `D`, `d`, `I`, `i`. For `X`, `x` it is the OR of:

- 1: the text is a built-in command.
- 2: the text is a null string that expands to another; a complete message
  about the expansion follows, with flag 0.
- 8: there is a chorded argument. Two more complete messages follow: the
  argument, with all numbers 0 but the count, and where it came from, as a
  full address in the style of button 3.

For `L`, `l`:

- 1: acme can do it without loading a file.
- 2: a message about the expansion follows.
- 4: the text is the name of a file or window, perhaps with an address.

A message whose flag has the bit 1 can be written back without its flag,
count and text. Then it is done as if `event` had not been open.

## What the page doesn't say

- what happens to open files of a window that is gone
- whether `event` can be opened twice
- what a program gets that doesn't read its events
- what a message written back does when its flag had not the bit 1
- whether looking up a file in `new`, without opening it, makes a window
- in what unit the numbers of a message count when a text has bytes that are
  no character
- whether a long write to `body` is one event or several
