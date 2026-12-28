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
