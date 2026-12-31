# The plumber's formats, exactly

For M21-T1, T2 and T4. It completes section 1 of `plumber.md` and corrects it where the two differ.
This says what Plan 9 and 9front do. What r9 does is in section 7 of `plumber.md` and in `reviews/M21-design.md`.

**Marks.** **M**: a manual page says it. **S**: only the source does. **MS**: both. **M≠S**: they disagree, and the
source is described. Where nothing else is said, Plan 9 and 9front do the same.

**Tried** means: the message library, the rule reader, the matcher and the regular expressions of both trees were
run on Linux, outside the repository, with cases of our own. The rest was only read. See "Not verified".

In examples `\n` is a newline, `\t` a tab and `\0` a zero byte. "Blank" means a space or a tab, nothing else.

## 1. The packed message

| # | Field | Ends at | |
|---|---|---|---|
| 1 | src, who sends | newline | MS |
| 2 | dst, the port | newline | MS |
| 3 | wdir, the directory | newline | MS |
| 4 | type | newline | MS |
| 5 | attributes, section 2 | newline | MS |
| 6 | number of bytes of the data | newline | MS |
| 7 | data | the count | MS |

- An empty field is an empty line. No field can be left out. (MS)
- The data begins right after the newline of the count. Nothing follows it: no newline, no zero byte. (S)
- The library's functions put a zero byte behind the data in memory. It is not counted and not sent. (S)
- The first five fields have no escape for a newline. The packer doesn't check: a newline in one breaks the message. (S)
- A zero byte in one of the first five fields cuts that field there for the reader. No error. (S, tried)

**The count.** The packer writes plain decimal: no sign, no blanks, no leading zeros. `0` for no data. (S)
The reader is lax, and the two trees differ (S, tried):

| Count line | Plan 9 | 9front |
|---|---|---|
| `5` | 5 | 5 |
| ` 5`, `+5`, `5x`, `5 ` | 5 | 5 |
| empty, `x` | 0 | 0 |
| `010` | 8, octal | 10 |
| `0x5` | 5, hexadecimal | 0 |
| `-1` | refused | refused |

A strict reader that takes only digits accepts all that either packer writes.

**Bytes after the data.** If more bytes are there than the count says, Plan 9 refuses the message. 9front takes the
counted bytes and drops the rest without a word. (S, tried)

### Examples

A. All empty, 7 bytes:

    \n\n\n\n\n0\n

B. src `plumb`, wdir `/usr/ann`, type `text`, attributes `click` = `3` and `addr` = `a b`, data `x.rs:12`. 49 bytes:

    plumb\n\n/usr/ann\ntext\nclick=3 addr='a b'\n7\nx.rs:12

C. src `db`, dst `edit`, wdir `/tmp`, type `text`, three attributes: `name` = `it's`, `eq` = `a=b`, `none` empty.
The data has 7 bytes: `a`, newline, `b`, zero byte, `c`, newline, newline. 55 bytes in all:

    db\nedit\n/tmp\ntext\nname='it''s' eq='a=b' none=\n7\na\nb\0c\n\n

## 2. Attributes

**Packing**
- `name=value`, with one space between two of them, none at the ends. No attributes: an empty line. (S; M: white space)
- An empty value is `name=`. (S)
- A value is quoted if it has a space, a tab, a `'` or a `=`. (MS) Nothing else causes quotes: not `"`, `#`, `$`, nor
  an empty value. (S)
- Quoted means: a `'` at both ends, and each `'` inside doubled. (MS, as in `rc`)
- A newline in a value isn't allowed (M). The packer doesn't check and writes it as it is, which breaks the message. (S)
- Names are written as they are, never quoted or checked. (S)
- Plan 9 cuts a value that needs quotes, without a word, when its quoted form is over about 4 KiB. 9front has no
  limit. (S)

**Reading** (S unless marked; all tried)

| Text | Result |
|---|---|
| `a=1  b=2`, tabs, blanks at the ends | a is `1`, b is `2` |
| `a=` or `a=''` | a is empty (M: an empty value isn't the same as no attribute) |
| `a='x y'z` | `x yz`: quotes may begin and end inside a value |
| `c='it''s'` | `it's` |
| `a='x y` | `x y`: a missing end quote is no error, the value goes to the end |
| `a=b=c` | `b=c`: only the first `=` counts |
| `=x` | an attribute with an empty name |
| `'a'=1` | the name is `'a'`, with its quotes. Quotes mean nothing in a name |
| `a=1 b c=3` | only a. **`b` has no `=`, so reading stops there**, and c is lost |
| `a = b`, `'a b'=1` | nothing |
| `a=1 a=2` | both are kept, in order |

- A malformed attribute is never an error. Those before it stay, it and all after it are dropped. (S)
- A newline ends the reading (M says so for one direction), also inside quotes.
- **The same name twice**: a lookup finds the first. A delete takes away only the first. (M for delete, S for both)
- Adding puts the new ones at the end and replaces nothing. (MS)
- Plan 9 cuts a value at 4096 bytes and reads the rest as the next attribute, which is then malformed, so the later
  ones are lost. 9front has no limit. (S, tried)

## 3. Reading in pieces

- The first piece must hold the whole header, which is all six lines with the newline of the count. (MS)
- With the header there, what is missing is the count less the bytes of data so far. The reader reads exactly that many
  more, puts them behind, and unpacks again from the start. (MS)
- An error and "not yet complete" are told apart only by that number: 0 with no message is an error. (MS)
- So **a header that isn't complete yet counts as malformed**, not as "read more". (S, tried)
- The library reads first at most 8192 bytes. A header longer than that can't be received. (S)
- If the rest ends early the message is dropped, and the caller sees an error. (S)
- No limit on the count, but for memory. (S)
- After an error nothing looks for the start of the next message. (S)

## 4. The rules file

### Lines

- A line ends at a newline. A zero byte ends one too. (S)
- **A last line without a newline is dropped without a word**, in files and in what is written to `rules`. (S, tried)
- Blanks before the first word are skipped. (S)
- No continuation lines. `\` has no meaning but in regular expressions. A quoted string can't go over a line. (S, tried)
- No limit on the length of a line, but see "Arguments". (S)
- A carriage return is an ordinary character. (S, tried)

What a line is, in this order (S):
1. Empty, or its first character that isn't blank is `#`: a comment.
2. It begins with the seven letters `include`: an include, or an error. So no variable can have a name that begins so.
3. Letters and digits, the first a letter; then blanks or none; then `=`: an assignment.
4. Else a rule: object, blanks, verb, blanks, argument. All three must be there.

`#` begins a comment only at the start of a line. After a rule it is part of the argument, see below. (S, tried)

### Sets

- An empty line, a line of only blanks and **a comment line** end a set. (MS)
- **An assignment ends a set too.** (S; M says only that they stand between sets)
- An `include` doesn't end a set, nor does the end of the included file. A set can go on over both. (S, tried)
- A set has at least one pattern and one action (MS), or only `plumb to` lines, which declare ports (MS).
- Patterns and actions may stand in any order. Patterns run in the order written, before any action. (S)

| In one set | |
|---|---|
| patterns, no action | error (MS) |
| patterns, `plumb to`, with or without one `start` or `client` | good (MS) |
| patterns, only `start` | good: it runs, and no port gets the message (S) |
| patterns, only `client` | read without error. It fails at the message unless that names a port (S, tried) |
| two of `start` and `client`, alike or not | error (MS) |
| no patterns, `start` or `client` | error (MS) |
| no patterns, several `plumb to` | good: each is declared (MS) |
| patterns, then two `plumb to`, also with the same port | error (S, tried) |
| two `plumb to`, then patterns | no error, and the last one counts (S, tried); better refuse it |

### Arguments

An argument is made of words as in `rc`, but there is no `^`: what touches is one word. (S)
- Outside quotes a blank ends the word. `'` begins and ends quotes, anywhere in the word. `''` inside quotes is one `'`.
- A missing end quote is no error. The word goes to the end of the line. (S, tried)
- `"` is an ordinary character. (S, tried)
- Variables are put in outside quotes only. What they hold stays in the one word, blanks and quotes too, and isn't
  looked at again for variables. (S, tried)
- **Only the first word counts, for all verbs but `start` and `client`. The rest is dropped without a word.**
  (S, tried; M≠S for `add`)

| Line | Meaning |
|---|---|
| `data set a b` | the data is `a` |
| `attr add a=1 b=2` | **only a is added** |
| `attr add 'a=1 b=2'` | both |
| `attr add e='x y'` | e is `x`, and `y` is dropped as malformed: the first reading took the quotes away |
| `attr add 'e=''x y'''` | e is `x y` |
| `type is text # note` | as without the note |
| `plumb start w a # note` | the program gets `a`, `#` and `note` |

For `add` the word is made first, variables too, and then read as in section 2. So blanks and quotes in a variable
make more attributes, or break them. (S)

**Limits.** A word has at most 4095 bytes. (S)
- A longer literal text is cut.
- If a variable doesn't fit in what is left, the whole word becomes a fixed text of 15 bytes that says it is too long.
  So a match of 5000 bytes replaces the data by that text. (tried, in both)
- In `start` or `client` the same case never ends: the plumber makes arguments until memory is out. (tried, Plan 9)

### Variables

**Names** are letters and digits of ASCII, the first a letter. No `_`. (S) After `$` the longest run of letters and
digits is the name. So `$0x` and `$wdirs` differ: a digit first is always one digit, and `$10` is `$1` and then `0`. (S)

**Unknown**: the `$` stays, and so does the name: `$nope` is the text `$nope`. No error. A `$` alone or at the end
stays. In `$$x` the first `$` stays and `$x` is put in. (S, tried)

**Assignment**: `name = value`, blanks around `=` are allowed (S, though M shows it in an example).
- The value is one word, by the rules above. The rest of the line is dropped. An empty value is allowed. (S, tried)
- It is evaluated at once, with the variables as they are then. The special ones can't be used there. (S)
- One for each line (M). A second one of the same name replaces the first. (S)
- No name is refused. One of a special name, such as `file`, works in `is`, `matches`, `to` and other assignments,
  and is hidden everywhere else. The manual's own example uses `file` that way. (S, tried)

**When variables are put in** (S, tried):

| Where | When | Special ones known? |
|---|---|---|
| assignments, `is`, `matches`, `to` | when the line is read | **no**: `$data` there is an unknown name and stays text |
| `isfile`, `isdir` with `arg`; `set`, `add`, `delete` | at the message | yes |
| `start`, `client` | at the message, after all patterns | yes |

In the last two rows **your own variables have the value they have at the message**, the last one given, even if the
assignment came later than the rule. `editor=sam` written to `rules` changes all earlier `client` lines.

**The special ones**

| Name | What it is | |
|---|---|---|
| `$0` to `$9` | the last `matches`, section 5. Empty if there is none | MS |
| `$src` `$dst` `$wdir` `$type` | the fields as they are now, after any `set` | MS |
| `$data` | the data now. **During the patterns and after a click it is still the whole text**, not the piece | MS, S |
| `$attr` | the attributes, packed as in section 2 | MS |
| `$file` | the name that the last good `isfile` found; else made from the data | MS |
| `$dir` | the same with `isdir`. After only an `isfile` it is **not** the directory of that file | MS |

- In `start` and `client`, `$data` is the piece, and `click` is gone from `$attr`. (S, tried)
- "Made from the data": the data itself if it begins with `/` or `wdir` is empty; else `wdir`, `/`, data. (S)
- `$file` and `$dir` are always cleaned: `.`, `..` and double `/` are worked out in the text. Empty gives `.`. (S)
- They are whole paths only if `wdir` or the data is one. (S, tried)
- There is no `$plan9`, `$user` or `$home`, and the environment isn't looked at. (S)
- Plan 9 only: any name of four characters that begins with `wdi` gives `wdir`. A mistake; 9front mended it. (S, tried)

### Objects and verbs

Objects: `arg`, `attr`, `data`, `dst`, `src`, `type`, `wdir`, and for actions `plumb`. (MS) `kind` is an old name for
`type`. (S) Verbs: `add`, `delete`, `is`, `isdir`, `isfile`, `matches`, `set`; for actions `to`, `start`, `client`. (MS)

"works": as described. "error": refused when read. "never": read without error, but the pattern always fails, with a
note on the plumber's error output. "nothing": the same note, does nothing, and the pattern **fits**. (S, partly tried)

| | `is` | `matches` | `isfile` `isdir` | `set` | `add` `delete` | `to` `start` `client` |
|---|---|---|---|---|---|---|
| `data` | works | works | works | works | error | error |
| `wdir` | works | works | works | works | error | error |
| `src` `dst` `type` | works | works | never | works | error | error |
| `attr` | never | never | never | nothing | works | error |
| `arg` | never | never | works | nothing | error | error |
| `plumb` | error | error | error | error | error | works |

- `is`: the same bytes, no pattern. (MS) Only up to a zero byte in the data. (S)
- `isfile`, `isdir` with `arg` look at the argument. With `data` or `wdir` they look at that field, and an argument must
  be there but isn't used. (S) With `data` after a click it is the whole text, so use `arg isfile $0`. (S)
- A name that doesn't begin with `/` is looked up as `wdir`, `/`, name. With an empty `wdir` that is under `/`,
  while `$file` without `isfile` stays relative then. (S, tried)
- `isfile` is true for anything but a directory. A file whose mode has no bits at all fails. (S, tried)
- `set`: always fits. (MS) `data set` also gives a new count, and forgets the piece of the click, section 5. (S)
- `add`: always fits. (MS)
- `delete`: the argument is one name. **M≠S**: by the manual it always fits; in the source it fails if the attribute
  isn't there. (tried)
- What `set`, `add` and `delete` change stays changed when a later pattern of the set fails. (MS)

### `plumb to`, `start`, `client`

- `plumb to port`: one word, fixed when read. `.`, `..` and `send` are refused. (S) `rules` and names with `/` aren't,
  but nobody can open such a port. (S) At most 47 ports; more are left out with a note on the error output. (S)
- **The port is compared first**, before any pattern: if the message has a dst that isn't the set's port, the set is
  skipped. (MS) A set without `plumb to` is never skipped. (S, tried)
- If the message has no dst once the patterns fitted, it gets the set's port. (MS) If `dst set` gave it one, that one
  holds, not `plumb to`. (S)
- `plumb start` and `plumb client`: each word is one argument of the program. An empty word is an empty argument. (S)
  The manual says "a shell program", but no shell is used. (M≠S)
- At most 100 arguments, 8 KiB together. More are dropped without a word. (S)
- The program is looked for as named, from the plumber's directory, then in `/bin`. The second isn't done if it begins
  with `/`, `./` or `../`. (S)
- It has `/dev/null` as input and the plumber's directory and name space. `wdir` isn't used. (S; M names the name space)
- **If the program can't be run the sender isn't told**, and a `client` message is kept all the same. (S)

What happens once a set fits (or none does, and the message has a dst):

| dst | Somebody has the port open | Nobody has |
|---|---|---|
| a port | a copy to each; nothing is started (MS) | `start`: run, message dropped (MS) |
| | | `client`: run, message kept for who opens it first (MS) |
| | | neither: dropped, the write fails (MS) |
| not a port | | **dropped, the write succeeds** (S; M suggests that it fails) |
| empty, the set has no `to` | | `start`: run. `client`: the write fails (S) |

`client` runs the program again for each message until the port is open. Kept messages have no limit and no age. (S)

### `include`

- `include name`. The name may be quoted as in `rc` (S; M says it isn't quoted). Variables are not put in. (S)
- After it only a word that begins with `#` may follow, then anything. (S) A name that begins with `#` is refused. (S)
- Search: the name as it is, from the directory the plumber runs in. Then `/sys/lib/plumb/name`, but not if it begins
  with `/`, `./` or `../`. (MS) The directory of the including file isn't looked at. (S)
- A file that isn't found is an error of the whole. (S)
- Files may be nested 10 deep below the first. One more is an error. (S, tried)
- It works in what is written to `rules` too. (S)

### Errors

- At the start the first error ends the plumber. The message has file and line, for each file of the nesting from the
  outside in. An error of a whole set gives the line that ends it. (S, tried)
- If the set ends at the end of the file, there is no file and line. (S, tried)

## 5. `matches`

**Without `click`, and always for fields other than the data**
- The pattern must fit the whole field, from the first byte to the last. (MS)
- A newline at the end of the data counts: `abc` doesn't fit `abc\n`. (S, tried)
- Data with a zero byte never fits. (S, tried) With a click only what is before the zero byte is looked at. (S)

**With `click`, for the data only** (MS for the idea, S for the rest)
1. The place is the number in the first attribute `click`. A text that is no number is 0. Below 0 nothing fits. (tried)
2. The search begins at each byte in turn, from byte 0 up to the byte whose number is `click`.
3. From each start it finds the leftmost match, and of those from there the longest. It may begin later than the start.
4. The first one that contains or touches the place is taken: its begin <= place <= its end.
5. If no start gives one, the pattern fails.

- Both ends touch. With `[a-z]+|[0-9]+` on `abc123` and `click=3` the piece is `abc`. (tried)
- An empty match counts if it is at the place. (tried)
- So it isn't "the longest piece around the place", but the first start whose match touches.

**The unit of `click`.** The manual says only "a number starting from 0". The senders (`rio`, `acme`, `sam`) count
characters. (S)

| | Place | Last start |
|---|---|---|
| Plan 9 | **bytes**: the first character that begins at that byte or later | byte `click` |
| 9front | characters | byte `click`, so too early after text beyond ASCII |

- `ééé abc` has 10 bytes in 7 characters. With `click=5` and `[a-z]+`, 9front takes `abc`; Plan 9 finds nothing. (tried)
- Right is: characters, with starts at each character up to the place.
- A `click` beyond the end is taken as the end. Both then read on beyond the data. Stop there. (tried)

**Several `matches` in one set**
- After a click each `data matches` must give exactly the same begin and end as the one before. (MS)
- Without a click nothing is compared, as each fits the whole anyway. (S)
- `data set` forgets the piece. A later `data matches` works on the new data, still with the old click. (S, tried)

**`$0` to `$9`**
- Each `matches` that fits replaces all ten, **on whatever field**. (S; M says "a data matches rule") One that fails
  changes nothing. Each set begins with all empty. (S)
- `$0` is the whole match, `$1` to `$9` the groups by their opening bracket. (MS) More groups are allowed, but have no
  name. (S)
- A group that took no part is empty. In Plan 9 **all groups after it are empty too**: `(a)?(b)` on `b` gives an empty
  `$2`. 9front gives `b`. (S, tried)

**After the set has fitted**, if a `data matches` used the click (S, tried):
- The first attribute `click` is removed, even if the piece is the whole text. M: only if it was expanded.
- The data becomes **`$0` as it is at the end**. So `wdir matches '/(.*)'` after the click makes the directory the data.
- If `data set` came after the last `data matches`, the data stays as set.

**Patterns** are those of regexp(6): `. * + ? | ( ) [ ] [^ ] ^ $ \`. (M)
- `\n` in a pattern is the letter `n`, as `\` only takes the meaning away. (S, tried) So a rule can't name a newline.
- `.` and `[^...]` never fit a newline. (MS, tried) A range can: `[\t-z]`, with a real tab, does. (tried)
- `^` fits at the begin of the text and after each newline, `$` at the end and before each newline. (MS, tried)
- **With `click`, `^` fits at every start of the search**: `^b` on `abc` with `click=1` fits. (S, tried)
- In a class `-` and `]` need a `\`. (M) A pattern with a fault is an error when it is read. (S, tried)

## 6. The files

| Name | Mode | |
|---|---|---|
| the directory | 500 | `rules`, `send`, then the ports as they were made |
| `rules` | 600 | |
| `send` | 200 | |
| each port | 400 | |

The modes are from the source. Owner and group are the user. The length is always 0. (S)
Another user can't attach. (S) Create, remove and changes of the attributes are refused. (S)
Opening for more than the mode allows is refused, as is truncate on anything but `rules`. (S)

### `send`

- Each open of `send` collects its own message. The offset of a write means nothing. (S)
- The first write must have the whole header. If data is missing, the write succeeds and the next ones go on. (S; M for
  the library) The last write gets the answer for the message. (S)
- The answer: success if the message went to a port or a program was started (or see "not a port" above). (MS)
- Failures: malformed; no set fitted and no dst; nobody has the port open and nothing to start; `client` without a
  port; a `start` or `client` with no words. (S; M for the second and third)
- After a malformed message the collected bytes are gone, and the next write begins a new one. (S)
- One write is at most one message. What follows is refused in Plan 9 with the whole, and dropped in 9front. (S)
- A close in the middle drops what was collected, and nobody hears of it. (S)
- **If no set fits but the message has a dst**, it goes to that port. "Unchanged", says the manual, but it has what
  failed sets changed. (M≠S, tried)

### `rules`, reading

It isn't the text as written but made anew at each read, from the offset. (S, tried)
1. For each variable, in the order first given: `name=value`, newline, newline. The value is the text as written after
   the `=` and its blanks, with quotes and the dropped rest of the line, not evaluated.
2. For each port, in the order made: `plumb to `, the name, newline. Ports of sets are in it too.
3. A newline.
4. For each set: patterns, then actions, each `object`, tab, `verb`, tab, argument, newline. After them a newline.

- The argument is the text as written, with its quotes and variables, and with a comment behind it.
- Comments are gone, included files are put in, `kind` is `type`. With nothing at all the file is one newline.
- Reading it back in gives almost the same rules, but a variable that was given twice has only its last value.

Example. This file:

    # mine
    ed = acme  # x
    type  is text
    plumb client window $ed
    plumb to edit

reads back as (tabs shown as `\t`):

    ed=acme  # x\n\nplumb to edit\n\ntype\tis\ttext\nplumb\tclient\twindow $ed\nplumb\tto\tedit\n\n

### `rules`, writing

- One program at a time may have it open for writing. A second one is refused. Reading is always allowed. (S)
- Writes add at the end, whatever the offset. (MS) New sets come after the old ones, so an old one that fits wins. (S)
- **Truncate** takes all sets away at once, at the open, before anything is written. Until the new ones are read no set
  fits. (S; M says that it clears) It works with an open for reading only, too. (S)
- **Truncate keeps the variables** (S) and the ports (MS).
- Sets take effect as soon as they are read, one by one. There is no change as a whole. (S)
- Text is collected over writes, and what is complete is read:

| | When a write is answered | At the close |
|---|---|---|
| Plan 9 | all up to the **last** empty line so far | the rest |
| 9front | only up to the **first** empty line | the rest, which may be most of the file |

- An "empty line" is here two newlines together. A line of blanks isn't one. (S)
- An error is the answer to the write, as a text without file and line. (S) **An error at the close is lost.** (S)
- So 9front tells only errors of the first set, if a file with several is written at once. (tried)
- After an error the sets before it stay, and the collected text isn't thrown away. It is read again at each later write
  and at the close. So **every later write fails too, and in Plan 9 the good sets come in again each time**.
  9front reads only from the bad part on again. (S, tried)
- In Plan 9, writes without an empty line use up one level of the nesting each, also over several opens. The close of
  the eleventh fails, and its text is lost. (S, tried) 9front mended it.

### Ports

- A port is made for each name in a `plumb to`, and never goes away. (MS)
- Only who has the port open when a message comes gets it, or who opens first if it was kept. (MS) Each gets a copy, in
  the order sent. (MS)
- A read waits until there is a message. It can be flushed, and nothing is lost by that. (S)
- A read gives at most what is asked for, at most one piece of the 9P connection, and **never more than one message**.
  With a small buffer the next read goes on in the same message. (S)
- The offset of the read means nothing. The place is kept for each open file. (S)
- The end of a message isn't marked. The reader knows it only by the count. (MS)
- If the reader closes, what it hasn't read is lost, also if it was the only one. (S)
- What waits has no limit. (S)

## 7. The programs

### plumb(1)

| Option | | |
|---|---|---|
| `-p file` | write there and not to `send` | MS |
| `-a attributes` | text as in section 2. Given again, it adds (S). Malformed ones are dropped without a word (S) | MS |
| `-s src` | else `plumb` | MS |
| `-d dst` | else empty | MS |
| `-t type` | else `text`. `-k` is an old name for it (S) | MS |
| `-w wdir` | else the current directory | MS |
| `-i` | the data is all of the input. Adds `action=showdata` if there is no `action` | MS |

- **M≠S: each argument is sent as a message of its own.** The manual says they are joined with blanks.
- `-i` with arguments, and neither of them, is an error of usage. (S) Empty input sends a message with no data. (S)
- An unknown option is passed over without a word. (S)
- It stops at the first message that fails. (S)
- Exit: empty if all is well. Else a word for usage, open, read, memory, or a failed send, with a line on the error
  output, which has the plumber's reason. (S) The manual has nothing on this.
- `send` is looked for in `/mnt/plumb`. Plan 9 then tries `/mnt/term/mnt/plumb`, and then mounts what `$plumbsrv` names.
  9front does neither. (S; M says only that it searches)

### plumber(4)

- `-p file`: the rules. Else `$home/lib/plumbing` (S), which the manual gives as `/usr/$user/lib/plumbing`.
- `-s name`, 9front only: the name in `/srv`. (MS)
- Else the name is `plumb.`, the user, `.`, a process number. (S) 9front's manual leaves out the user.
- Plan 9 puts that name into `$plumbsrv` (MS). 9front doesn't. (S)
- `-p` without a file: Plan 9 takes the default; 9front says how to use it. An unknown option: Plan 9 ignores it. (S)
- It reads the rules first. If the file can't be opened, has an error, or `$user` or `$home` is missing, it ends with
  an error, and nothing is mounted. (S)
- Then it posts, mounts itself on `/mnt/plumb`, and the command returns. So when it is back the files are there. (S)
- Errors in rules written later never end it. (S) It ends when its connection does. (S)

## 8. Traps

1. `plumb a b` sends two messages, not `a b`. (M≠S)
2. `attr add a=1 b=2` adds only a. All verbs but `start` and `client` take one word. (M≠S)
3. `attr delete x` fails if there is no x. (M≠S)
4. `click`: Plan 9 counts bytes, 9front characters, and both step by bytes. Senders count characters.
5. The data after a click is the last `$0`, whatever field it is from.
6. `$data`, `$file` and the like are plain text in `is`, `matches` and `to`. An unknown name is no error.
7. Your own variables have their last value in `start`, `client`, `set` and so on, but the value of that moment in
   `is`, `matches` and `to`.
8. A comment or an assignment in the middle of a set ends it.
9. A last line without a newline is lost.
10. A message to a port that doesn't exist vanishes, and the write succeeds.
11. An error in rules is lost at the close, and one in a write spoils all later writes of that open.
12. Truncate keeps variables.
13. A header that comes in two writes is refused. Only the data may come in pieces.
14. A malformed attribute hides all after it. Twice the same name: the first counts, so the sender's wins over `add`.
15. A set that failed may have changed the message for all after it, its dst too.
16. `^` fits anywhere up to the click.
17. A set without `plumb to` also takes messages that name a port.

## Not verified

- Nothing was run under Plan 9 or 9front. "Tried" is their code on Linux with a small layer of ours below it.
- Sections 6 and 7 were read, but for `rules` as text, which was tried without the file server.
- Several reads at once on one open port were not looked at in full.
- Whether groups inside a match are chosen the same way in both trees was tried with one pattern only.
- What happens when messages are matched while the rules change: there seems to be no lock.
- Whether the plumber really ends when nobody has it mounted, as it has a post in `/srv`.
- What `rio`, `acme` and `sam` do beyond the unit of `click`.

Files read, in both trees unless said: `sys/man/1/plumb`, `2/plumb`, `4/plumber`, `6/plumb`; `6/regexp` (Plan 9);
`sys/lib/plumb`; all of `sys/src/libplumb` and `sys/src/cmd/plumb`; of `sys/src/libc/port` cleanname, tokenize, atol;
`sys/src/libregexp`, the parts that compile and run; where `click` is set in `rio` (both), `acme` and `sam` (Plan 9).
