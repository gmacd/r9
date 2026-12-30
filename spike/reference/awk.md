# What awk does

From awk(1) of Plan 9 and 9front, and for what the page leaves open from their `sys/src/cmd/awk`: `awkgram.y`, `lex.c`, `lib.c`, `main.c`, `re.c`, `run.c` and `tran.c`
of Plan 9, and `popen.c` of 9front, read on 2026-12-30. The page is the base. **src** marks what only the sources say, **r9** what we do otherwise or decided ourselves.

## Command line

`awk [-F fs] [-safe] [-v var=value] [-f progfile | prog] [file ...]`

- `-f` may come several times: the files are one program. `-f -` is standard input. `-v` may come several times, and is done before the program starts. `--` ends the options.
- `-F t` is a tab (**src**), and the value has the escapes of a string.
- `-safe`: no commands, no files to write or read by the program, no `ENVIRON`. **src** These are errors of syntax. The operands are still read, also those that the program puts in `ARGV`. **r9** `close` and `fflush` are allowed, as they reach nothing new.
- **r9** `-mf n` and `-mr n` are taken and do nothing, as nothing has such a limit. `-d` and `-V` are left out.
- An operand `var=value` is an assignment, done when its turn as a file comes, with the escapes of a string. A name starts with a letter or `_`; `a==b` is a file (**src**).
  Those behind the last file are done before `END`. `-` is standard input. An empty operand is passed over. Without a file, standard input is read.
- **src** A file that can't be opened ends the program.
- `ARGV[0]` is `awk`. The program may change `ARGV` and `ARGC`, and what they are when a file's turn comes counts.

## Program

- Items are separated by newlines or `;`. An item is `pattern`, `{ action }`, `pattern { action }`, `pattern, pattern { action }`, `BEGIN { }`, `END { }` or
  `function name(a, b) { }`, also with `func`. The brace is on the pattern's line. Several `BEGIN` are done in their order, `END` too.
- A newline may follow `{`, `&&`, `||`, `,`, `do`, `else`, the `)` of `if`, `for` and `while`, the `;` in `for`, and `\` anywhere. `#` starts a comment.
- A statement ends with a newline, `;` or before `}`. There may be a `;` before `else`.
- A range starts and may end at the same record. Each range has its own state.
- **src** With only `BEGIN` no input is read. `exit` in `BEGIN` or in an action goes on to `END`; in `END` it stops. `next`, `nextfile` can't be in `BEGIN`, `END` or a function,
  `break` and `continue` only in loops, `return` only in functions, and functions not in functions.
- **r9** All that can be known before the start is an error then, with file and line: a call of a function that isn't defined or with too many arguments, a name that is an array in one place and none in another.

## Words

- A number is decimal with fraction and exponent. `.5`, `1.` and `1e3` are numbers; in `1e` the `e` is a name.
- Strings have `\" \\ \/ \n \t \r \f \b \v \a`, one to three octal digits, `\x` with hexadecimal digits. Another character after `\` stands for itself. A string ends on its line.
  **r9** `\x` takes at most 6 digits and gives that character, an octal number a byte. `\` with a newline is nothing.
- `/` starts an expression where an operand is expected, and divides otherwise. In it `\/` is `/`. It ends on its line.
- `^` and `**` are the power, `^=` and `**=` its assignment.
- A `(` right after a name makes it a call of a function that the program defines. Built-in functions may have a blank there.

## Expressions, from the weakest

| | | |
|---|---|---|
| `= += -= *= /= %= ^=` | right | the left side is a variable, element or field |
| `?:` | right | |
| `\|\|`, then `&&` | left | the right side is done only if it matters |
| `< <= == != > >= ~ !~ in`, `cmd \| getline` | don't chain; `cmd \| getline` does | |
| concatenation | left | an operand can't start with `+` or `-` |
| `+ -`, then `* / %` | left | |
| `! + -` before an operand | | so `!x ~ y` is `(!x) ~ y`, and `-2^2` is -4 |
| `^` | right | `2^-1` works |
| `++ --` | | |
| `$` | | `$i++` is `($i)++`, `$NF-1` is `($NF)-1` |

- `(i, j) in a` looks for an element with two subscripts. `x in a` doesn't make the element, `a[x]` does.
- In `print` and `printf` without parentheses `>` is where the output goes. **src** What follows `>`, `>>`, `|` and `getline <` goes up to `+ -`, but isn't a concatenation.
  **src** In such a list there are no comparisons at all; **r9** has them, but for `>`, and has no `cmd | getline` there.
- An expression in `/ /` alone is a match with `$0`. As an operand of `~`, and as an argument of `match`, `split`, `sub` and `gsub`, it is the expression.
  **src** Right behind `~` it is all of the right side, so `$1 ~ /a/ $2` is a concatenation.
- **src** An assignment does its right side first, then the subscripts at its left.

## Values

- A value is a number, a string, or both. Both are: a variable nobody has set, which is 0 and the empty string; and what comes from outside and looks like a number: fields, `$0`,
  elements by `split`, `ARGV`, `ENVIRON`, assignments on the command line, and in **r9** variables set by `getline`.
- It looks like a number if it is one with blanks before and after. **r9** Only decimal numbers count, neither `inf` nor `nan`, and none that is too large to be one.
- Two values are compared as numbers if both are numbers or both, or else as strings, by their bytes.
- A condition is false for the number 0 and for the empty string. What is both goes by the number, so a field `0` is false and the string `"0"` true.
- A string in arithmetic is the number it starts with, or 0. A number as a string is `%.30g` if it is whole, and else as `CONVFMT` says. **src** `print` uses `CONVFMT` too;
  **r9** goes by the page, with `OFMT`.
- **src** Dividing by 0, also with `%`, ends the program. `%` has the sign of its left side.
- **src** `$x` where `x` is no number ends the program, and so does a negative field.
- Subscripts are strings. Several are joined with `SUBSEP`. **r9** `for (k in a)` goes by the order of their bytes, over what was there at its start; what has been deleted since is passed over.
- Scalars are passed by value, arrays by reference. Parameters without an argument are local variables, and may become arrays.

## Records and fields

- `RS` counts for the next record. **src** Only its first character does. If it is empty, records are separated by empty lines, several being as one, and those at the start are passed over.
  What is behind the last separator is a record if it isn't empty.
- **src** `FS` counts for the next record too. One blank: fields are what is between blanks, tabs and newlines. Another single character: that one, not as an expression. Empty: each character.
  Longer: an expression, whose empty matches don't count. A newline always separates for a single character; in **r9** also for an expression if `RS` is empty.
- An empty record has no fields. Otherwise there is one more than separators.
- Setting `$0` makes new fields. Setting a field makes a new `$0` with `OFS` between, when it is next used (**src**). A field behind `NF` makes those between, empty. Reading one is an empty string and changes nothing.
  **src** Setting `NF` changes no `$0`; **r9** cuts or adds fields, and makes it anew.
- **r9** `$0`, `NF` stay in `END` what they were for the last record.
- `getline` gives 1, 0 at the end, -1 for an error:

| form | sets |
|---|---|
| `getline` | `$0 NF NR FNR` |
| `getline var` | `var NR FNR` |
| `getline <file`, `cmd \| getline` | `$0 NF` |
| `getline var <file`, `cmd \| getline var` | `var` |

  **r9** An error of the main input ends the program, for the first two forms as for the rules.

## Functions

- `length` without parentheses or argument is that of `$0`; of an array its elements. Lengths and places are in characters from 1, for `substr`, `index`, `match` too.
- **src** `substr(s, m, n)`: `m` and `n` are cut to whole numbers, and `m` below 1 is 1 before `n` counts, so `substr("hello", 0, 2)` is `he`.
- `match` sets `RSTART` and `RLENGTH`, 0 and -1 without a match.
- `split` takes its separator as `FS` is taken, and empties the array first. **r9** An empty string always gives 0.
- `sub`, `gsub`: the leftmost longest match, for `gsub` each from the end of the last; an empty one right behind a match doesn't count, so `gsub(/x*/, "-", s)` makes `-a-b-` of `ab`.
  In the replacement `&` is the match, `\&` is `&`, `\\&` is a backslash and the match, `\\\&` is `\&`; other backslashes stay. The third argument is a variable, element or field, and is set only if there was a match.
- `srand(n)` gives the last seed; without `n` it takes the time. The first seed is 1, so a program has the same numbers each time. `rand` is above 0 and below 1. **r9** The generator is our own.
- `int` cuts off. **src** `log`, `exp`, `sqrt` and powers out of range warn; the result is 1; **r9** the result is what the arithmetic gives, such as `nan`.
- `utf(n)` is the character with that number. `tolower`, `toupper`: **r9** all letters that have one of the other case, not only those of ASCII.
- `printf`, `sprintf`: `% d i o x X u c s e E f g G`, with flags, width, precision and `*`. **src** `%c` is a character by its number, or the first one of a string. Too few arguments end the program, more are done and dropped.
  **r9** Width and precision of `%s` and `%c` count characters, and an unknown conversion is an error.
- `system(cmd)`, `close(name)` and `fflush([name])`. **src** `close` is a statement. **r9** It is a function, as the page has it. It gives 0, the command's status, or -1 if nothing had that name or output to it failed.
- **r9** A command's status is 0 if it is empty, its number if it is one, and else 1.

## Files and commands

- `print > name` empties the file at the first time and then goes on until `close`; `>>` adds from where the file ended when it was opened. The same name in both, and in different statements, is the same file. A command is known by its text.
- **r9** The time order between standard output and other files is kept only at these points.
- **src** `/dev/stdin`, `/dev/stdout` and `/dev/stderr` are the descriptors 0, 1 and 2, on any system. `getline <"-"` is standard input.
- Commands are done by `rc -c`. **src** At the end all are closed and awaited.
- **r9** Output is kept back, and written before a command starts or `system` runs, whenever more input has to be read, by `close` and `fflush`, and at the end. Plan 9 writes what goes to files and commands at once.
- `ENVIRON` has the files of `/env`, without functions of `rc`. **r9** The elements of a list have the byte 1 between, as in the file.

## Expressions of regexp(6)

- As in our `lib/regexp`, so without `{n}` and `[:name:]`. **src** `.` is as in `regexp(6)`, and also these work: `\t \n \f \r \b`, octal and `\x` numbers, which are then literal characters (**r9** an octal number is that of a character here, not a byte), `()` for nothing, and in a class `-` at its start or end without a `\`.
- **r9** `^` and `$` match only at the ends of the whole string, and `.` and a negated class match a newline too, since a record or string may have several lines. If `lib/regexp` lacks that, it gets an option.
  Without it `^` in paragraph mode would match in the middle.
- **r9** An empty expression, also as an alternative, matches the empty string: `$0 ~ s` is true for an empty `s`.

## Errors

- **src** Output that can't be written when a file is closed is only a warning. **r9** So it is for `close`, which gives -1, but at the end of the program it is an error like any other. If the program ends with an error already, it is a warning again.
  An error of writing while input is read is that of the output, and ends the program.
- **r9** `next`, `nextfile`, `exit`, `return`, `break` and `continue` can't be in the parentheses of a `for`.
- **r9** `%d` of what is no number (`nan`) is 0. `close` needs its parentheses, and so do all functions but `length`. In a class `]` and `/` need a `\`.

- **src** A message has `awk: `, the text and the line. **r9** `awk: file:line: text`, or without the file if the program is on the command line. The status of `awk` is `error`, or the number of `exit` if it isn't 0.
