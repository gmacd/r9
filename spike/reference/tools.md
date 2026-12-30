# Everyday tools: what the manual pages say

For M19. From section 1 of the Plan 9 4th edition manual, fetched from `9p.io/magic/man2html/1/<name>` on 2026-12-30, and from the same
pages of 9front, `sys/man/1/<name>` in the clone that PROCESS.md names, all paraphrased. Where they differ Plan 9's page counts, and it is said. Where both are silent, the ruling
is r9's and is marked **r9**. For a few facts that no page gives, such as a column's width, 9front's `tail.c`, `tr.c`, `du.c`, `xd.c`, `strings.c`, `sum.c`,
`dd.c`, `comm.c`, `join.c` and `split.c` in `sys/src/cmd` were read on the same day, before anything was written. They are marked **9f**. No code is taken from them.
Plan 9's own files of these names were compared with them afterwards.

An error is printed and is the exit status as for r9's other commands.

## tail

`tail [+-number[lbc][rf]] [file]`, `tail [-fr] [-n nlines] [-c nbytes] [file]`: copies the file, or standard input, from a place on.

- `+number` is from the beginning, `-number` from the end. `l` lines, `b` 1024-byte blocks, `c` bytes. Default `-10l`.
- Lines from the beginning count from 1, blocks and bytes from 0. `+0f` prints all and goes on watching.
- `r`: the lines from the end in reverse order. `f`: at the end, watch and print what is added.
- In the second form the numbers have the sign.
- It knows nothing of UTF.
- **9f** `r` with no number is all lines. `r` can't go with bytes, `f` or a place from the beginning. A file that gets shorter is
  read from its start again. A pipe is not watched past its end.
- **r9** A length of 0 doesn't count as shorter, since many devices give it for files that aren't empty.
- **r9** A last line without a newline is a line. It gets a newline with `r` only. Two numbers are a usage error.
  It looks once a second.

## tr

`tr [-cds] [string1 [string2]]`: copies standard input. A character of `string1` becomes the one in the same place in `string2`, whose last
character is repeated when it is the shorter.

- `-c` `string1` is all characters not in it, in order. `-d` deletes those in `string1`. `-s` of a run of one output character that
  is in `string2` leaves one.
- `-x` that isn't first is the range from the successor of the character before up to `x`, and may be empty. `\` and 1 to 3 octal digits, or
  `\x` and 1 to 6 hexadecimal digits (4 in 9front), are a character's number. `\` and another character is that character.
- **9f** `-d` takes one string, `-ds` two, and all else two.
- **r9** For a character that is twice in `string1` the first counts. A `string2` with nothing in it is a usage error where something is to
  become one of its characters, and so is a number that is no character. A byte that is no part of a rune is as U+FFFD for the strings, and is copied as it
  is if it isn't changed. A `-` at the end is itself.

## du

`du [-aefhnqstu] [-b size] [-p SI-prefix] [file ...]`: the Kbytes of each file, and of all in a directory, the current one by default. A directory has
the sum of what is in it. Sizes are rounded up to 1024 bytes, or to `-b size`, which may end with `k`.

- Prints a line for each directory in it and for each operand. `-a` for each file too, `-s` only for the operands.
- `-f` no warnings. `-n` bytes, and sets `-a`. `-t` the time of last change, `-tu` of last access, `-q` the qid's path, instead of the size.
- `-e` as `%g`. `-h` below 1024 with a prefix of 1024s. `-p` in units of the prefix, in upper or lower case; the empty one is 1.
- **9f** A line is the number, a tab and the name. The names under an operand have it before them. `-n` doesn't round. A qid's path is
  16 hexadecimal digits. `%g` has 6 digits. With `-t`, `-q` and `-h` the unit is 1. A directory that was already seen is passed over: in r9 below one operand, so that each operand's number is right by itself. (`-r` of 9front is left out.)
- **r9** `-h` may print 1024 by rounding. `-u` alone is as `-tu`. The prefixes are `k M G T P E`.

## xd

`xd [option ...] [-format ...] [file ...]`: dumps in groups of 16 bytes, a line for each format, after the address, which later lines of the group
have padded with blanks and not zeros. A format is a size, `1 b`, `2 w`, `4 l` or `8 v`, big-endian, and a style, `o x d`. `4x` if none is given.

- `-c` as `1x`, with ASCII characters and C's escapes where possible. `-R` the same with runes. `-a` and a style: that of the addresses.
- `-u` writes after each group. `-r` prints a run of equal groups as the first and a line `*`.
- `-s` reverses the bytes in each group of 4 before anything is printed. In 9front it has little-endian units instead, which is the same for `4`, and better for `2` and `8`.
- **9f** The address has 7 places, and a space after it. A unit has a space before it and zeros up to the width of its largest value; a character has 3
  places. The escapes are `\t \r \n \b`. A last group that is short is filled with zeros to a whole unit. At the end is a line with the length. With several files
  each has its name before it.
- **r9** `-R` has the rune in the place of its first byte and blanks in the others, also where these are in the next group. With `-s` a last group of 4 that is short is
  filled with zeros first, and all of it is printed. There is no space after the last address. Size or style may be missing, and is 4 or `x`.

## strings

`strings [-m min] [file ...]`: the runs of `min`, 6 by default, or more characters that can be printed: U+0020 to U+007E, and from U+00A0 on (to
U+FFFF in Plan 9's page, all in 9front's). Prints the offset in decimal and the text. After 70 characters the line ends with three dots, and the next has the offset where it goes on.

- **9f** The offset has 8 places, then a colon and a space. With several files each has its name and a colon before it.

## sum

`sum [-5r] [file ...]`: a 32-bit checksum in hexadecimal that depends on the length too, the number of bytes, and the name.

- `-r` System V's `sum -r`, with the length in blocks of 1024. `-5` System V's default, in blocks of 512.
- **9f** The default is the CRC with the reflected polynomial `edb88320`, that starts at 0 and has no last complement, of the bytes and then of the
  length's low 4 bytes, highest first, each xored with `cc 55 cc 55`. It has 8 digits, a space and the length in 6 places. The others have 5
  digits and the blocks in 6 places. Then a space and the name.
- `-r`: 16 bits, rotated right by one before each byte is added. `-5`: the sum of the bytes, with its high 16 bits added to the low, twice.
- `md5sum` and `sha1sum` are on the page too, and not in this task.

## dd

`dd [-option value] ...`: copies standard input to standard output, by blocks.

- `-if f`, `-of f`; `-ibs n`, `-obs n` 512 by default; `-bs n` both, and then blocks are written as they were read if there is no conversion.
- `-skip n` reads n blocks and drops them. `-iseek n`, `-iseekb n` seek forward n blocks or bytes of the input, `-oseek n`, `-oseekb n` from the start of the
  output. `-count n` only n input blocks. `-files n` joins n inputs. `-trunc 0` leaves the output's length. `-quiet 1` no summary.
- `-conv` with a list of `block unblock lcase ucase swab noerror sync ascii ebcdic ibm`. `block` makes lines into blocks of `-cbs n`, filled
  with blanks; `unblock` takes the blanks off again and adds a newline; without `cbs` they do nothing. `sync` fills each input block. `noerror` goes on after an error.
- A number may end with `k`, `b` (512) or, in 9front, `m`, and `x` multiplies.
- **9f** The summary is `2+1 records in`, `records out`, and `truncated records` if `block` cut any, on descriptor 2.
- **r9** A block of a file is read whole, by as many reads as it takes; a pipe or the console gives what one read has. `ascii`, `ebcdic` and `ibm` are refused (decision 81). `-count 0` copies nothing. A block whose read failed has what was read before; with `noerror` it is
  written even when that is nothing, `sync` fills it with zeros, and the input goes on behind it. A last line or block that is short is finished as the others.
- **r9** `lcase`, `ucase`, `swab`, `block` and `unblock` are conversions for `-bs`; `sync` and `noerror` are not. Seeking in a pipe does nothing, by seek(2), so `dd` refuses `-iseek`, `-iseekb`, `-oseek` and `-oseekb` there.

## comm

`comm [-123] file1 file2`: of two files in order, three columns: lines only in the first, only in the second, and in both. A flag leaves its column out.
`-` is standard input. A column has a tab before it for each that is printed left of it. The order is by bytes.

## join

`join [options] file1 file2`: a line for each pair of lines whose join fields, the first by default, are the same: that field, the rest of the first line, the rest of
the second. Both files are in order by that field. `-` is standard input.

- Fields are separated by spaces and tabs, several as one and none at the start; the output has a space. With `-t c` each `c` counts, and the output has it too.
- `-a n` has also the lines of file n without a pair, `-v n` only those. `-e s` is for an empty output field. `-1 m`, `-2 m`: the field of each file; `-j1 m`,
  `-j2 m` the same.
- `-o list`: the output's fields, `0` for the join field or `n.m`, with commas between, or as separate arguments.
- **9f** `-j m` is for both.
- **r9** Lines of the second file with one join field are kept in memory, so neither has to be a file that can be read again. A field
  that a line doesn't have is empty.

## split

`split [option ...] [file]`: pieces of 1000 lines in `xaa`, `xab` to `xzz`.

- `-n n` or `-l n` lines. `-e expression` starts a piece at each line that matches, and there may be several; if there is a subexpression in parentheses
  the piece has the name that it matched. `-f stem` instead of `x`. `-s suffix` is added to names from `-e`. `-x` leaves the matching line out. `-i` ignores case, and
  has the names, but for the suffix, in lower case.
- **9f** The suffix is only for names from a subexpression, which have no stem. What comes before the first match goes to the first of `xaa` and on. After `xzz` the
  rest goes to the last file, and `split` says so.
- **r9** With `-e` the last line gets a newline if it has none. An empty file makes no piece. A name that comes twice is the later piece's.

## chmod

`chmod mode file ...`: changes the mode of each file. The mode is octal, or `[who] op permission`.

- Octal: `0400 0200 0100` read, write and execute (search) for the owner, `0070` for the group, `0007` for others.
- Who: letters of `u g o a`; `a` is all three and the default. Op: `+` adds, `-` takes away, `=` sets, and resets all other bits. Permission: letters of `r w x`, `a` append
  only, `l` exclusive use, `t` temporary.
- **9f** (`chmod.c`) An octal mode changes only the nine permission bits, and leaves append, exclusive and temporary. With `=` the bits of those not named stay, and append, exclusive and
  temporary are set or cleared as the letters say. No permission after the op is allowed. The other files are done after one that fails.
- **r9** An octal mode is at most `0777`. Nothing checks a mode before M20. Files in memory (`ramfs`) refuse `a`, `l` and `t`.

## time

`time command [arg ...]`: runs the command, and then prints on descriptor 2 its user, system and real time in seconds, and the command line.

- **9f** (`time.c`) The line is as `0.01u 0.02s 1.50r`, a space, a tab, a space and the command with at most five arguments and then `...`. If the status isn't empty it follows as ` # status=`.
  `time` has the command's status. The command is looked for as it is, and then in `/bin`. An interrupt ends the command, and `time` still prints.
- **r9** The times are those that the kernel gives with the end of the command, so the real one starts at the fork. A name with a `/` is not looked for in `/bin`, and one without is only there.

## cal

`cal [month] [year]`: a month's calendar. The month is 1 to 12, a name in lower case or its first three letters; the year 1 to 9999. What is missing is the current one. One argument
above 12 is a year, and all its months are printed. The calendar is England's: `cal sep 1752` lacks the days from 3 to 13. The year always starts in January.

- 9front adds `-s 1..7`, the first day of the week from Monday to Sunday. Sunday is the default.
- **9f** (`cal.c`) A month is a line with three blanks, the name's first three letters and the year; the days of the week `S M Tu W Th F S`, each in 2 places, with a space between; and a line for each of 6 weeks, with nothing
  after the last day. A year has three months side by side, with three blanks between, each under its name, and the year alone above. Years up to 1752 are Julian.
- **r9** `sept` is a month too, and a name may have capital letters. A year has no empty lines at its start and end, and a month none after its last week. The date is GMT, as `date` has it. `-s` is taken from 9front.

## diff

`diff [-abcefmnruw] file1 ... file2`, where `-u` is 9front's: which lines have to change to make `file2` from `file1`. For what the page leaves open Plan 9's and 9front's `sys/src/cmd/diff` were read on 2026-12-30.

- If one of the two is a directory, the file in it that has the other's last name is taken. Of two directories the files of the same name are compared, text as text and others as by `cmp`;
  `-r` goes into directories that both have. With more than two names each is compared with the last.
- A change is a line `n1an3,n4`, `n1,n2dn3` or `n1,n2cn3,n4`, where a range of one line is one number. For `a`, `n1` is the line after which the new ones come, and for `d`, `n3` the
  same in the second file. Then come the lines of the first file after `< `, and those of the second after `> `.
- `-m`, or more than one pair: before the first change of a pair is a line `diff file1 file2`.
- `-b`: blanks (spaces and tabs) at the end don't count, and other runs of blanks are equal. `-w`: no white space counts.
- `-n`: `file1:n1,n2 c file2:n3,n4`. `-e`: a script for `ed` that makes the second file of the first. `-f`: a similar one in the opposite order, not for `ed`.
- `-c`: three lines of context around each change, with changes joined whose contexts overlap, and `- ` and `+ ` before the lines. `-a`: the whole file as context.
- `-u`, from 9front's page: `--- file1` and `+++ file2`, then for each group `@@ -line,len +line,len @@` and the lines with ` `, `-` or `+` directly before them.
- It finds a smallest set of changes, but for rare cases. The status is empty without differences, else `some`, and `error` for trouble.
- Not mended, says the page: a line of only `.` spoils a script of `-e` or `-f`.
- **From the sources**: between `<` and `>` lines of a `c` is a line `---`. `-e` prints the last change first, `n1,n2c` and the new lines and then `.`; `-f` prints `cn1 n2`. With `-c` a group starts with
  `file1:n1,n2 - file2:n3,n4`, and lines of context have two blanks. The line of `-m` has the letter of the form, `diff -c file1 file2`. In directories: `Only in dir: name`, in the default form and with `-n` only, and `Common subdirectories: a and b`
  without `-r`. Names are in the order of their bytes. Files that aren't text and differ: `binary files a b differ`. `-` is standard input, which in r9 is read once for all the `-`. Of several forms the last one counts. A last line without a newline is as one with it.
- **r9** A file is text if its first 8192 bytes have no zero byte and none that is no part of a rune. Several names may be compared with a last one that is no
  directory, as the page has it. After an error the other pairs are still compared, and the status is `error`. The changes are found by the algorithm
  of E. Myers, "An O(ND) Difference Algorithm and Its Variations", 1986, and are always a smallest set.
- **r9** A file that only one directory has is a difference for the status, in every form. Where one directory has a file and the other a directory of that name the line is
  `dir is a directory and file is not`; Plan 9 looks in the directory for a file of that name.

## ns, and /proc/n/ns

`ns [-r] [pid]` prints the name space of a process, by default its own, as commands of `rc` that could make it again. Read on 2026-12-30: ns(1), proc(3), namespace(6), `sys/src/cmd/ns.c`, and
for the file `devproc.c`, `devsrv.c` in `sys/src/9/port` of both systems.

The command:

- It reads `/proc/pid/ns`, writes its lines anew, and quotes a name that `rc` would take apart. A mount from `/net/x/n/data` gets the address that it is connected to; `-r` leaves these as they are.
- Names are wrong if a file has been renamed since, says the page.

The file, read only:

- One line for each member of each mount point, `bind flags new old` or `mount flags server old spec`, and last `cd dir`. Flags are `-` and letters: `a` after, `b` before, `c` create. A plain bind has none.
- **From the sources** The lines are in the order in which the binds and mounts were made, not in that of the table. So the script makes unions in the right order.
- **From the sources** Names are those from the time of the bind. The server is `#s/name` if it is posted, or else the name of the pipe. Plan 9 looks through the posted files at each read;
  9front keeps the name with the channel when it is posted, so it stays after the file is removed.
- **From the sources** Plan 9 gives one line for each read, whatever the offset, and looks for the next in the table as it is then. 9front quotes names in the file.

What r9 has and lacks:

- A member has the name that was walked and its flags. A mount point has only the file's identity, not its name, and no order: a free place in the table is used again.
- The mount call gets a descriptor and a spec. The spec goes to the server and is not kept. Opening a posted file gives the posted channel itself, with the pipe's name; nothing leads from it to the name in `/srv`.
- The working directory is kept with its name.

To decide in the task: names in the file are quoted, as in 9front, since a name may have a blank; and the name of a posted server is kept with the channel, as in 9front, since a mount outlives the file in `/srv`.
