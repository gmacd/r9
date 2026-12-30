# Plan 9 commands: what the manual pages say

From the Plan 9 4th edition manual, section 1, fetched from
`9p.io/magic/man2html/1/<name>` on 2026-12-28 and paraphrased. A brief
that implements one of these names this file. Where a page is silent
the line says so, and the brief makes the ruling: nobody fills a gap
from memory.

## cat

`cat [ file ... ]`

- Reads each file in sequence and writes it to standard output; with no
  file, standard input. Output is written in blocks as read.
- Silent on diagnostics and exit status.

## echo

`echo [ -n ] [ arg ... ]`

- Writes its arguments separated by blanks and ended by a newline; `-n`
  leaves the newline off.
- Exit status `write error` if a write to standard output fails,
  otherwise empty.
- Silent on escapes (there are none) and on no arguments.

## wc

`wc [ -lwrbc ] [ file ... ]`

- Counts lines, words, runes, syntactically invalid UTF codes and bytes
  in the named files, or standard input if none.
- A word is a maximal string delimited by spaces, tabs or newlines.
  Runes include invalid codes.
- The options select the counts, in that order of letters: `l` lines,
  `w` words, `r` runes, `b` broken UTF codes, `c` bytes. With no option:
  lines, words, bytes.
- Silent on the output format, the order of fields, a total for several
  files, diagnostics and exit status.

## ls

`ls [ -dlmnpqrstuFQT ] name ...`

- A directory argument lists its contents; a file argument repeats its
  name with what was asked for. No argument lists the current directory.
- Sorted alphabetically by name by default.
- `-d` list a directory, not its contents.
- `-l` long: mode, file system type (the device's `#` letter), instance
  or subdevice number, owner, group, size in bytes, time of last
  modification. With `-u`, the access time.
- `-m` the user who last modified the file.
- `-n` do not sort.
- `-p` print only the final path element.
- `-q` print the qid: path, version, type.
- `-r` reverse the sort.
- `-s` size in Kbytes for each entry.
- `-t` sort by modification time, latest first.
- `-u` with `-t` sort by access time; with `-l` print it.
- `-F` add `/` after directories and `*` after executable files.
- `-T` print `t` before a temporary file, a dash otherwise.
- `-Q` do not quote names that hold characters special to `rc`.
- The mode under `-l` is 11 characters: `d` directory, `a` append-only,
  `-` plain; then `l` for exclusive access or `-`; then three `rwx`
  triplets for owner, group and others, `-` where not allowed.
- Silent on exit status and diagnostics, and on the exact columns.

## rm

`rm [ -fr ] file ...`

- Removes files or directories; a directory only if empty.
- `-f` do not report files that cannot be removed.
- `-r` remove a directory's whole contents and then the directory.
- Silent on no arguments and on exit status.

## cp, mv

`cp [ -gux ] file1 file2`, `cp [ -gux ] file ... directory`,
`mv file1 file2`, `mv file ... directory`

- First form: `file2` is any name but an existing directory. Second
  form: each file goes into the directory under its own name, as by
  separate commands of the first form.
- `cp` copies the contents of a plain file. If `file2` exists its mode
  and owner are kept; otherwise it gets `file1`'s mode.
- `-x` set `file2`'s mode and modification time from `file1`. `-g` set
  the group. `-u` set the group and the user.
- `mv`: in the same directory, a rename; otherwise as `cp -x` and then
  removal of `file1`. It renames directories but will not move one into
  another directory. No flags.
- All refuse to copy or move a file onto itself.
- Silent on other messages and on exit status.

## mkdir

`mkdir [ -p ] [ -m mode ] dirname ...`

- Makes the directories. `-p` makes missing parents and does not
  complain if the directory exists. `-m mode` the permissions, default
  0777.
- Exit status empty if all were made; otherwise a diagnostic and the
  status `error`.

## date

`date [ option ] [ seconds ]`

- Prints the date as `Tue Aug 16 17:03:52 CDT 1977`.
- `-u` GMT, not local time. `-n` the time as seconds since the epoch.
- With `seconds`, converts that time and not the present.
- Local time comes from `$timezone`.
- Silent on exit status.

## test

From test(1), read at 9p.io on 2026-12-28. `test expr`. True is an
empty status; false, or no arguments, a status that is not empty (the
page names no text). Operators and operands are separate arguments.

- Files: `-e f` exists; `-f f` a plain file; `-d f` a directory;
  `-r f`, `-w f`, `-x f` readable, writable, executable; `-s f` exists
  with a size above zero (the page also lists `-s` among those that
  are always false: r9 takes the size meaning); `-A f` append-only;
  `-L f` exclusive-use; `-T f` temporary; `-t fd` the descriptor
  (default 1) is `/dev/cons`.
- `a -nt b`, `a -ot b`: a was modified later, earlier, than b.
- `f -older t`: f is older than t, where t is a count of seconds since
  the epoch, or spans back from now such as `3d12h` (letters `y`, `M`,
  `d`, `h`, `m`, `s`).
- Strings: `s1 = s2`, `s1 != s2`, `-n s`, `-z s`, and `s` alone (not
  empty; deprecated).
- Numbers: `n1 -eq n2`, and `-ne`, `-gt`, `-ge`, `-lt`, `-le`.
  `-l string` is the string's length where a number is wanted.
- `! e`, `e -a e`, `e -o e`, `( e )`; `-a` binds tighter than `-o`.
- `-b`, `-u`, `-g` are always false.
- It does not complain of arguments left over.

## sleep

`sleep time`: seconds, which may have a fraction.

## tee

`tee [-i] [-a] files`: copies standard input to standard output and to
each file. `-a` appends; `-i` ignores interrupts.

## touch

`touch [-c] [-t time] file ...`: sets each file's modification time to
now, or to `time` (the page does not give its form: r9 takes seconds
since the epoch). A missing file is made, unless `-c`. It does not
touch directories.

## sort

From sort(1), read at 9p.io on 2026-12-29. `sort [-cmuMbdfginrw] [-t x]
[-k pos1[,pos2]] [+pos1 [-pos2]] [-o output] [-T dir] [file ...]`

- Sorts the lines of all files together. By default the key is the whole
  line and the order is by runes. Lines whose keys are equal are ordered
  with all bytes significant.
- `-b` ignores leading spaces and tabs; `-d` only letters, digits and
  white space count; `-f` folds onto upper case without accents; `-i`
  only 040 to 0176 count; `-w` ignores spaces and tabs; `-n` a number;
  `-g` one with an exponent; `-M` a month, anything else before January;
  `-r` reverses; `-tx` fields are separated by `x`.
- `+m.n -m.n`: skip `m` fields and `n` characters; the key ends just
  before the second position. Letters after a position override all the
  global ones; `b` goes with each position. `-k m.n,m.n` is POSIX's.
- `-c` checks one file; `-m` the files are sorted already; `-u` one of
  each set of lines whose keys are equal, with `-m` and one file the
  first; `-o` may be an input; `-T` a directory for temporary files.
- The page is silent on these, and r9 rules: `-r` also reverses the
  order by all bytes, the `r` of a key does not; `-u` always keeps the
  first; `-c` with `-u` also finds equal keys; the `n` of `-k` counts
  from 1, as in POSIX; no separator is part of the end of a key.
- r9 compares bytes, which for UTF-8 is the order of runes. It sorts in
  memory, so `-m` changes nothing and `-T` is taken and not used.
- With `-o f` and `f` an input, r9 writes `f.~sort` and renames it. One
  that is there already is not touched: `sort` says to remove it.

## uniq

From uniq(1), read at 9p.io on 2026-12-29. `uniq [-udc] [-num] [+num]
[file]`: of adjacent lines that are equal, writes the first.

- `-u` those not repeated, `-d` one of those repeated, `-c` all, each
  after its count and a tab.
- `-num` ignores the first `num` fields with the blanks before each,
  then `+num` that many characters.

## basename

`basename [-d] string [suffix]`: removes everything up to the last
slash, then `suffix` if the rest ends with it, and prints that. `-d`
prints what is before the last slash instead, or `.` if there is none.

## cmp

`cmp [-lLs] file1 file2 [offset1 [offset2]]`: prints a message when the files differ. `-l` prints for
each difference the byte's number in decimal and both bytes in hexadecimal, `-L` the line number of
the first, `-s` nothing. The comparison starts at the offsets: `0x` hexadecimal, `0` octal, else
decimal. The status is empty for the same, `EOF` when only the length differs, `open` for a file
that can't be, and else `differ`. The page does not give the message's
words, what the first byte's number is, or the status when a read fails: r9 counts from 1, and gives
the error.

## pwd, pbd

`pwd` prints the current directory's path, as it was entered. `pbd`
prints only its last element, with no newline.

## lc

`ls -p` through a program that sets columns (`mc`). An rc script,
`/rc/bin/lc`.

## The profile

From rc(1): `rc -l`, or an rc whose argument zero starts with `-`,
reads `$home/lib/profile` if it is there before its input. An
interactive rc does not otherwise.

## kill

From kill(1), read at 9p.io on 2026-12-30: `kill name ...` prints commands that end all processes of
that name, for `rc` to read. The page doesn't give the lines. 9front's `rc/bin/kill`, read on the same day,
has each in a subshell, so that one that fails doesn't end the `rc` that reads them. r9 does so too. Its
lines write to `ctl`, as those of `slay` do, and don't send a note.
