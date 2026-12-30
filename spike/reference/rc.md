# Plan 9 rc: what the manual says

From the Plan 9 4th edition manual page rc(1), fetched from
`9p.io/magic/man2html/1/rc` on 2026-12-28 and paraphrased. Where the
page is silent this file says so and the brief rules. Nobody fills a
gap from memory.

`rc [ -srdiIlxepvV ] [ -c command ] [ -m initial ] [ file [ arg ... ] ]`

## Command lines

- A command line is commands separated by `&` or `;`, ended by a
  newline, run left to right. rc does not wait for a command followed
  by `&`; its process id goes to `$apid`. When a command not followed
  by `&` ends, `$status` gets its wait message, the null string on
  success.
- Backslash-newline is a blank. Backslash is otherwise not special.
- `#` to the end of the line is ignored, except in quotes.

## Simple commands

- A sequence of arguments interspersed with redirections. If the
  first argument names a function or a built-in, rc runs it. A name
  starting with `/` is the path to run. A name with no initial slash
  is looked for in the directories of `$path`; the first executable
  found runs. A script starts with `#!` and the full path of a shell.
- The first word cannot be a keyword unless quoted: `for in while if
  not switch fn ~ ! @`.
- Silent on a name with a slash that is not first.

## Arguments and variables

- An unquoted word: one or more characters, none a blank, tab,
  newline or one of `# ; & | ^ $ = ` ' { } ( ) < >`. One containing
  `*`, `?` or `[` is a pattern.
- A quoted word is in single quotes; a quote inside is written `''`.
- `(arguments)`: the list of the members of each element. Lists have
  no structure within: `echo hi there everybody` and `((echo) (hi
  there) everybody)` are the same.
- `$argument`: the value of the variable the argument names; values
  are lists of strings. Levels of indirection are possible. A number
  n names the n-th element of `$*`, empty if there is none.
- `$argument(subscripts)`, no space before the parenthesis: the
  elements asked for, origin 1; a subscript may be `m-n` or `m-`.
- `$#argument`: the number of elements; a variable never assigned has
  none.
- `$"argument`: one string, the elements separated by spaces; the
  empty string for none.
- `` `{command} ``: runs it, reads its standard output and splits it
  at the characters of `$ifs`, by default blank, tab and newline.
- `<{command}` and `>{command}`: the command runs asynchronously with
  its standard output or input on a pipe; the argument's value is the
  name of a file for the other end. `cmp <{old} <{new}`.
- `argument^argument`: with the same number of components, pairwise;
  otherwise one must have exactly one component and the other be
  non-empty, and it is joined to each. Silent on other cases.

## Free carets

A `^` is inserted between words with no white space between them:
whenever `$`, `'` or `` ` `` follows a quoted or unquoted word, or an
unquoted word follows a quoted word. If an unquoted word immediately
follows `$` and has a character other than a letter, digit, `_` or
`*`, a `^` goes before the first such character. `cc -$flags $stem.c`
is `cc -^$flags $stem^.c`.

## Patterns

- `*` any sequence; `?` any one character; `[class]` any in the
  class, complemented when its first character is `~`; `a-b` in a
  class is a range.
- `/` must be matched explicitly, and so must the first character of
  the components `.` and `..`.
- A pattern is replaced by the names it matches; one that matches
  none stands for itself.
- Matching is done after all other operations: `x=/tmp echo $x^/*.c`
  matches `/tmp/*.c`.

## Redirections

- `>file`, `>>file` (append), `<file`.
- `<<marker`: a here document, the lines up to one holding only the
  marker. With an unquoted marker `$word` is substituted, and a `^`
  after it is deleted; with a quoted marker nothing is substituted.
- `<>file`: opened once for reading and writing, on standard input.
- A number in brackets after the operator names another descriptor:
  `>[2]junk`. `>[a=b]`, `<[a=b]`, `<>[a=b]` make `a` a copy of the open
  `b`. `>[a=]` or `<[a=]` closes `a`.
- Redirections are done left to right: `>/dev/null >[2=1]` sends both
  to `/dev/null`; `>[2=1] >/dev/null` sends 2 to where 1 was.

## Compound commands

- `left | right`; `|[fd]` connects the pipe to the left command's
  `fd` in place of 1; `|[a=b]` connects `b` of the left to `a` of the
  right.
- `&&` runs the right if the left's status is null, `||` if it is
  not. `! command` inverts the status. `@ command` runs it in a
  subshell.
- `if(list) command`; a list is commands separated by `&`, `;` or
  newline. `if not command` must follow an `if`, and runs when that
  condition failed.
- `for(name in arguments) command`; `for(name) command` uses `$*`.
- `while(list) command`; an empty list is true.
- `switch(argument){list}`: the list is searched at its top level for
  commands starting with `case`; the argument is matched against each
  word after `case` as a pattern, except that `/` and a leading `.`
  need no explicit match; on a match the commands up to the next
  top-level `case` or the brace run.
- `{list}` groups.
- `fn name{list}` defines a function: called by name, `$*` is saved
  and set to the rest of the arguments. `fn name` removes it. Both
  take several names.
- `fn note{list}`: functions named `sighup` (hangup), `sigint`
  (interrupt), `sigalrm` (alarm), `sigfpe` are called when rc gets the
  note; `fn note` alone restores the default. `sigexit` is called
  when rc is about to end.
- `name=argument command`: assignments and redirections may precede
  any command and last until it ends. With no command assignments
  stay; redirections are made and undone, so `>file` makes or empties
  the file and no more.
- Precedence: `|` binds tightest; `!` and `@` are between; `&&` and
  `||` are lowest. Silent on `&&` against `||`.

## Built-ins

- `. file ...`: runs the file, found through `$path`, with `$*` the
  rest.
- `builtin command ...`: the built-in, ignoring a function of the
  name.
- `cd [dir]`: default `$home`; `dir` is looked for through `$cdpath`.
  The directory is printed when an entry other than the empty one or
  `.` led to it.
- `eval [arg ...]`: the arguments joined by spaces are run as input.
- `exec [command ...]`: rc is replaced by the command.
- `flag f [+-]`: set, clear or test the flag `f`.
- `exit [status]`: default `$status`.
- `rfork [nNeEsfFm]`: `n` RFNAMEG, `N` RFCNAMEG, `e` RFENVG, `E`
  RFCENVG, `s` RFNOTEG, `f` RFFDG, `F` RFCFDG, `m` RFNOMNT; with no
  letters, `ens`.
- `shift [n]`: drop the first n (default 1) of `$*`.
- `wait [pid]`: for that process, or for all outstanding ones.
- `whatis name ...`: each name's value in a form rc can read: an
  assignment, a function definition, `builtin name`, or the full path
  of an executable.
- `~ subject pattern ...`: status null if the subject matches any
  pattern, with the relaxed rule of `switch`. The patterns are not
  expanded as file names.

## Environment

Each variable with a non-empty value and each function has an entry
in the env device. A variable's is its value, components separated by
ctrl-a (`\001`). A function's is the rc input that defines it, under
the name `fn#name`. At start rc reads both back.

## Special variables

`$*`; `$apid`; `$home`; `$ifs` (blank, tab, newline); `$path` (`.
/bin`; its use is discouraged: bind what is needed into `/bin`);
`$pid`; `$prompt` (`'% ' ' '`: the first before each command, the
second when more lines are needed); `$status`; `$cdpath`.

## Invocation

- No arguments: commands from standard input. Otherwise the first
  argument names a file of commands and the rest are `$*`.
- `-c string` commands from the string. `-s` print the status after a
  command that fails. `-e` exit when a simple command fails. `-i`
  interactive (also when there are no arguments and standard input is
  a terminal); `-I` never. `-l` (or argument zero starting with `-`)
  read `$home/lib/profile` first. `-m file` in place of
  `/rc/lib/rcmain`. `-v` echo input to descriptor 2. `-x` print each
  simple command before running it. `-r` debugging. `-p`, `-d`
  nothing.
- By default rc exits on any note, except when interactive, where an
  interrupt stops what it is doing and it reads a new command.

## History

The page has none. Plan 9 has two scripts for it, `"` and `""`: 9front's `rc/bin/"` and `rc/bin/""`, read on 2026-12-30. They find the lines of the window's text,
`/dev/text`, that start with a prompt. `" prefix ...` prints those commands that start with the arguments, each once, and without one the last. `"" prefix ...` prints
the last of them and runs it in a shell of its own. Commands that start with `"` don't count.

r9 differs, as history is to outlast the window and the machine:

- An interactive shell adds what it reads to the file `$history`, if that is set. The profile sets it to `$home/lib/history`.
  The shell makes it, for its owner only and as a file that is only added to, so that shells which write at once lose nothing, also after it was removed. A `ramfs`, which is the home without a disk, has no such files.
- The scripts look in that file. So they need no prompt of a certain form, and find commands of several lines.
- `""` runs the command in the shell itself, so that `cd` and assignments work.

## Bugs the page lists

No way to match a pattern against a whole list. Using `~` to test
`$status` changes it. Functions containing here documents don't work.
Free carets are not inserted next to keywords.

## Silent

What a redirection that fails does to a shell that is not interactive:
9front's `sys/src/cmd/rc/exec.c`, read on 2026-12-30, ends the shell, as
r9 does (decision 23). How a pipeline's status is formed and shown; a name with an inner
slash; `&&` against `||`; concatenation of unequal lists; the
defaults of `$home` and `$cdpath`; `-V`; what an interactive rc does
on hangup or alarm.
