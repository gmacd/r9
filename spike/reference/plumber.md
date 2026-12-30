# The plumber: a review for M21

Written on 2026-12-30 for `milestones/M21.md`. Sections 1 and 7 to 11 are by one agent, from the manuals and sources of Plan 9 and 9front and from r9 at 947f7a0; sections 2 to 6 by another,
from manuals, papers and specifications. All in our own words. **Unverified** marks what is from memory or was not found. No code is written before the user has decided section 9.

In short:

- A program sends a piece of text with where it comes from. Rules, a text file of the user's, say what it is and which program gets it. The programs don't know each other.
- The server is small. The care is in the rules, in what a click means, and in what may start a program.
- r9 has most of what it needs: `lib/regexp`, a server in `lib/acme` whose reads wait, and menus that are scripts.
- **A click on a line of a stack needs two things more**: lines in the stacks (M17-T13), and the sources on the card. Today neither is there.
- Rust writes places as `file.rs:12:5`, which Plan 9's rules don't know.

## 1. Plan 9 and 9front

**A message** (`plumb(6)`)
- Six lines of text: who sends it, the port it goes to, the directory it was sent from, its type, its attributes, and the number of bytes of the data. Then the data, the only part with newlines in it.
- All may be empty but the number. The type is `text`; no other is in use. Attributes are `name=value`, quoted as in `rc`.
- Attributes with a meaning: `click`, the place in the data that was pointed at, in characters; `addr`, the place in a file; `action=showdata`, to show the data itself and not a file of that name; `filename`, the name for that.

**The files** (`plumber(4)`), under `/mnt/plumb`
- `send` takes messages. A long one may come in several writes, as its length is in it. The write returns when the message is queued for a port or a program started, which doesn't say that anybody read it; when no rule fits it fails, and the sender knows.
- One file for each port that a rule names. A read waits for a message. **Each program that has the port open gets every message**, in order. One read gives a part of one message at most.
- `rules` reads as the rules in force. A write adds some, an open with truncate takes all away first. One program at a time writes it. A port, once there, stays.
- All is the user's alone, by the modes, and another user can't attach.
- It posts a name in `/srv` and says it in `$plumbsrv`, so that other name spaces mount it. 9front lets the user choose the name.

**Rules**
- The file is sets of lines, with an empty line between. The first set whose patterns all fit does its actions, and no other is looked at. So the order is from special to general.
- A pattern is a part of the message, a verb and an argument: `is`, `matches`, `isfile`, `isdir`, and three that change the message: `set`, `add`, `delete`.
- `matches` must fit the whole part. **With `click` it fits the longest piece around the place that was pointed at**, and that piece becomes the data. Several `matches` on the data in one set must fit the same piece: so the first says how far a file name goes, and the second that it ends in `.c`.
- `isfile` and `isdir` look the name up from the directory of the message, and give `$file` or `$dir`, whole.
- `$0` to `$9` are what the last `matches` found. Variables are set between the sets; `include` takes in another file, first from the plumber's own directory, then from `/sys/lib/plumb`.
- Actions: `plumb to` names the port. When nobody has it open, `plumb start` runs a program and drops the message; `plumb client` runs it and keeps the message until the port is opened. With neither the sender gets an error.
- A set with only `plumb to` declares a port. A message that names a port of its own goes there when no set fits.
- The arguments of a started program are made one by one, so a name with blanks stays one argument. **But a rule that starts `rc -c` with `$0` in it gives the text to a shell**, and some of the rules that come with it do.

**Found in the sources, and not in the manual**
- The changes that `set` and `add` make stay when a later pattern of the set doesn't fit, and the next sets see the changed message. The manual says to put them last for that reason.
- The search for the piece around a click starts at each character in turn, from the start of the text up to the click.
- A message that is kept for a program that never opens the port stays for ever, and comes to whoever opens the port next. Kept messages and those that a slow reader hasn't fetched have no limit.
- The plumber looks for files in its own name space, as it was at its start. What was mounted later in a window isn't there. The manual names this as its one fault.
- A started program has no input, and the plumber's name space and directory, not the sender's.

**Who uses it**
- A window's menu has `plumb`: it sends what is selected, or else the word around the last click, up to blanks, with `click`. The directory is the window's `wdir`, a file that the shell writes at each `cd`. When it fails the cursor shows it for a moment.
- `acme`, button 3: the text swept, or the word up to blanks with `click`, and the directory of the window's file. When the plumber refuses or isn't there, `acme` looks for itself: a file, an address, or the next place of the text. It reads the port `edit`: it opens the file at `addr`,
  or with `showdata` makes a window with the text.
- `acme` sends a message to the same port when it has `Put` a file, and mail, faces and others have ports of their own. `B file:line` sends one from the shell.
- The rules that come with it: pictures and documents to their viewers, addresses of the web and of mail, files with a place to the editor, C headers looked up in `/sys/include`, pages of the manual by `ls(1)`, and RFCs.
- 9front's rules know more endings and characters, and let a place end in a colon, as compilers write it.

Files read, in both trees: `sys/man/1/plumb`, `2/plumb`, `4/plumber`, `6/plumb`, `4/rio` and `1/rio` in parts; `sys/lib/plumb`; `sys/src/cmd/plumb` match.c and fsys.c, and the differences of the others; in Plan 9 the parts of `rio/wind.c` and `acme/look.c` that send and take messages.

Many pages were read through a tool that summarises them, so look at the page itself before relying on exact words or default values. The CVE texts are from `https://cveawg.mitre.org/api/cve/<number>`.

## 2. The paper, and Plan 9 from User Space

**The paper** <https://9p.io/sys/doc/plumb.html> (checked against the troff text in the Plan 9 tree)
- The decision where text goes is taken out of the programs and put in one place, so all of them behave alike. The author names acme as one that had such rules built in before.
- A message without `click` must match whole. So the user can select exactly, or only point and leave the rest to the rules.
- Several `matches` in one rule set must agree on the same piece of text. That keeps a full stop out of a file name, and `horse.gift` from being an image.
- No match: the write to `send` fails, with a string that says why.
- The write returns once the message is queued. The sender doesn't learn whether it was handled, and a message is lost if its receiver exits first. The author chose this so that a sender never blocks, and calls such losses rare and easy to see.
- Everyone who has the port open gets a copy.
- Rules are text in a file. A wrong rule makes the write fail with a message, and there is no restart.
- The first version, for Inferno, couldn't tell whether a port was open. That was the reason to make it a file server.
- Security is one remark: nobody else may open my plumbing files. The paper's own example of a rule deletes the home directory.
- Open in the paper: a menu to choose another destination (the lack was "not keenly felt"), the clipboard as a port that keeps its message, and rules that look at the contents of a file.

**Acme before it** <https://9p.io/sys/doc/acme/acme.html>
- A click is widened to a likely file name, and is used only if that file exists. Otherwise the word under the click is searched for in the window.
- Names are relative to the directory in the window's tag. There is no global directory.
- An address after the colon may be a line, a pattern or a range. Without a file name it is for the same window.
- A file that is open already is shown, not opened twice.

**Later, by users**
- The Plan 9 wiki has a "nice trick": a rule that hands the matched text to `rc -c`, so that a message can mount a file system in the plumber's name space. Any program that can plumb can then run any command. <https://plan9.io/wiki/plan9/using_plumbing/>
- The reason for that trick is a real limit: the plumber sees its own name space, not the sender's. plumber(4) lists it as a bug.
- The wiki also uses it between machines: each program must have the plumber mounted and see the same files. (same page)
- A user who wrote rules missed counts in the regular expressions, and wrote `[0-9]` ten times for an ISBN. <https://mostlymaths.net/2013/04/just-as-mario-using-plan9-plumber.html/>
- One user runs the plumber mostly for `B file` at a shell. <https://news.ycombinator.com/item?id=4534852>
- Another describes button 3 in newer acmes: the plumber first, a search in the window only if nothing matches. <https://news.ycombinator.com/item?id=1154650>
- For the terminal `st`, a user names what was needed: the shell's directory (OSC 7), a mouse binding, a command that plumbs, and an editor that listens. <https://news.ycombinator.com/item?id=15544775>

**Plan 9 from User Space**
- Rules are in `$HOME/lib/plumbing`, and `include` looks in its own `plumb` directory. <https://9fans.github.io/plan9port/man/man4/plumber.html>
- It is no mount: the service is posted as `plumb`, and programs reach it with a 9P library. (same page)
- Added are `-f` (stay in the foreground) and the variable `$plan9`. The rule language is otherwise as in plumb(6). <https://9fans.github.io/plan9port/man/man7/plumb.html>
- The example rules of the manual know `:12` and `:#12`, not `:12:5`. (same page) Its rule files do have a pattern for line and column, which becomes an acme address; seen only in a search result.
- plumb(3) says that `plumbsend` depends on seeing the details of write errors, so they chose the calls that keep the text. <https://9fans.github.io/plan9port/man/man3/plumb.html>
- `9term` sends the selection, or the text between blanks around the cursor if nothing is selected. <https://9fans.github.io/plan9port/man/man1/9term.html>
- `awd` is called from the shell's `cd` and writes the directory into the tag, so that names in a shell window resolve. <https://9fans.github.io/plan9port/man/man1/acme.html>

## 3. Desktops

**Unix**
- `xdg-open` takes one file or URL. Its exit codes tell a missing file (2), a missing tool (3) and a failed action (4) apart. <https://portland.freedesktop.org/doc/xdg-open.html>
- Defaults are in `mimeapps.list` files: the user's first, then the system's. An entry whose program is missing is skipped and the next is tried. A more specific type wins over an explicit default for a broader one. <http://specifications.freedesktop.org/mime-apps/latest-single/>
- In a `.desktop` file, `%f` and `%u` become one argument, also with blanks in them. They must not stand inside quotes, and what they expand to isn't expanded again. <http://specifications.freedesktop.org/desktop-entry/latest-single/>
- D-Bus: a message to a name without an owner starts the program, and is held until that has started or failed. On failure the sender gets an error. A flag says "don't start anything". <https://dbus.freedesktop.org/doc/dbus-specification.html>
- The same specification still has a note that a time limit ought to exist and isn't defined.
- Portal OpenURI: `file:` URIs are refused; a local file is passed as an open descriptor. An option `ask` forces the choice, otherwise a default or the last choice may be used. <https://flatpak.github.io/xdg-desktop-portal/docs/doc-org.freedesktop.portal.OpenURI.html>
- Why portals ask: the user's choice in a dialog of the system **is** the permission, so the program needs no general one. <https://docs.flatpak.org/en/latest/sandbox-permissions.html>
- Focus: under Wayland the starter gets a token from the compositor and passes it on. It can be tied to the click, is good once, and the compositor may refuse it. <https://wayland.app/protocols/xdg-activation-v1>

**macOS** (Apple's archived guides)
- Launch Services: the user's choice first, then extension, then type, then tie-breakers such as the newest version. If several are left, the choice is not specified. <https://developer.apple.com/library/archive/documentation/Carbon/Conceptual/LaunchServicesConcepts/LSCConcepts/LSCConcepts.html>
- A type identifier can conform to others, so a program for text gets HTML too. <https://developer.apple.com/library/archive/documentation/FileManagement/Conceptual/understanding_utis/understand_utis_conc/understand_utis_conc.html>
- Services: each says for which selections it is offered, for example at most one word, or text that contains a file path. The wait for an answer has a limit, 30 seconds by default. <https://developer.apple.com/library/archive/documentation/Cocoa/Conceptual/SysServices/Articles/properties.html>
- Data detectors find dates, addresses, links and phone numbers. Apple warns not to use them to validate, since they drop uncertain matches silently. <https://developer.apple.com/documentation/foundation/nsdatadetector>

**Windows**
- A verb is a command line in the registry with `%1` in it. The manual says always to quote `%1`. <https://learn.microsoft.com/en-us/windows/win32/shell/fa-verbs>
- Without a verb, the first of these is used: `open`, the default verb, the first in the registry, `openwith`. <https://learn.microsoft.com/en-us/windows/win32/shell/context>
- For URL handlers it admits that quoting isn't enough: a quote or backslash in the URL can still add arguments, so the handler must distrust its whole command line and ask before anything dangerous. <https://learn.microsoft.com/en-us/previous-versions/windows/internet-explorer/ie-developer/platform-apis/aa767914(v=vs.85)>

**Android** <https://developer.android.com/guide/components/intents-filters>
- An explicit intent names the component and always reaches it. An implicit one goes to whoever has a filter that fits.
- One match starts at once. Several give a dialog, where the user may set a default. None gives the sender an exception.
- Services should be started only explicitly: the sender can't know who answers, and the user doesn't see it. `bindService` refuses implicit ones since Android 5.0.

**Fuchsia and Haiku**
- Fuchsia: the first open of a protocol starts its provider. If no route exists, the reason goes to a log and the client sees only a closed channel. <https://fuchsia.dev/fuchsia-src/concepts/components/v2/capabilities/life_of_a_protocol_open>
- Haiku: a type has a default program, and one file can have its own. The extension is the last resort. <https://www.haiku-os.org/docs/userguide/en/filetypes.html>
- Haiku's rules for recognising contents carry a number as priority, and a call checks a rule and says what is wrong with it. <https://api.haiku-os.org/classBMimeType.html>

## 4. Editors and terminals

**Finding `file:line:column`**
- kitty hints: a pattern with named groups `path` and `line`; without one it looks for `path:line`. It marks all matches on the screen and one is chosen by key. <https://sw.kovidgoyal.net/kitty/kittens/hints/>
- kitty open actions: entries separated by blank lines, all criteria must fit, the first entry wins. Very close to plumbing rules. <https://sw.kovidgoyal.net/kitty/open_actions/>
- iTerm2: acts only if the text is an existing file or directory, except in a mode named "always". The command gets name, line, the text before and after the click, and the directory **of that line**, since it records the directory per line. <https://iterm2.com/documentation-preferences-profiles-advanced.html>
- WezTerm: a list of patterns that become URLs. A list of one's own replaces the defaults, unless one starts from a copy of them. <https://wezterm.org/config/lua/config/hyperlink_rules.html>
- tmux: a binding can use the word, line or hyperlink under the mouse. <https://man.openbsd.org/tmux.1>
- VS Code: URLs, then files **that exist**, then folders, then any word as a search. The last kind is called low confidence and isn't underlined. There is a command to pick links by keyboard. <https://code.visualstudio.com/docs/terminal/basics>
- VS Code: without the shell's directory, a name that occurs often gives a list to choose from. With it, the right file opens. <https://code.visualstudio.com/docs/terminal/shell-integration>
- Emacs: a list of known message formats, and a list of directories in which to look for the file. A second list holds additions for one project. <https://www.gnu.org/software/emacs/manual/html_node/emacs/Compilation-Mode.html>
- vim: formats in order, the first that fits wins, so broad ones go last. Lines that don't fit are kept but marked not valid. <https://vimhelp.org/quickfix.txt.html>
- vim follows "entering directory" messages of `make` in a stack, checks that the file exists, and otherwise tries the other directories. (same page)
- vim: `%c` counts bytes, `%v` screen columns. (same page) So "column" has no one meaning.

**OSC 8** <https://gist.github.com/egmontkob/eb114294efbcd5adb1944c9f3cb5feda>
- A program marks text as a link to a URI. Only bytes 32 to 126 may occur in it; the rest is encoded.
- `file://` needs the host name. If it isn't this host, the terminal must not open the local file of that name.
- It says nothing on line numbers. Tools differ: ripgrep has a format for each terminal or editor (from a search result, <https://github.com/BurntSushi/ripgrep/discussions/2611>).
- Its security section first sees nothing to worry about. It then advises: only known schemes, no opening on a plain click, show the target first, perhaps ask.
- kitty has a setting to ask first, and one to show the target; by default it doesn't show it. <https://sw.kovidgoyal.net/kitty/conf/>

**Made after the plumber**
- Lists name `xplumb` (selection of X11 to the plumber), `halfwit/plumber` (a script), and links for Kakoune and Emacs. <https://asyncial.github.io/plan-9-linux> <https://gitlab.com/fdedden/xplumb>
- `st` has several patches that send the selection and the directory to a command. <https://st.suckless.org/patches/right_click_to_plumb/>
- Go: `9fans.net/go/plumb` reads and writes messages; nothing in its documentation is a server. <https://pkg.go.dev/9fans.net/go/plumb>
- wmii has an event file over 9P, but no plumber in its manual was found. <https://manpages.debian.org/jessie/wmii/wmii.1.en.html>

## 5. What goes wrong

**Text becomes an option**
- CVE-2017-1000117, git: a crafted `ssh://` URL could run any program on the machine. (That the host began with `-` is from memory.)
- CVE-2018-1000006, Electron on Windows: a URL adds switches to the program. The advice was to end the options with `--`. <https://electronjs.org/blog/protocol-handler-fix>
- CVE-2017-18266, `xdg-open`: arguments injected through `$BROWSER`.
- CVE-2017-1000083, Evince: a file name in an archive that begins with `--` was read by `tar` as an option.
- CVE-2026-123014, iTerm2: encoded NUL bytes passed the check, became blanks later, and added an option to `man` that names a pager to run.
- POSIX: after `--` everything is an operand. <https://pubs.opengroup.org/onlinepubs/9699919799/basedefs/V1_chap12.html>
- Emacs' manual: quoting for a shell doesn't help against a leading `-`; better to call the program without a shell. <https://www.gnu.org/software/emacs/manual/html_node/elisp/Security-Considerations.html>

**Text reaches a shell or an interpreter**
- CVE-2014-9622, `xdg-open`: the URL was evaluated by the shell.
- CVE-2023-46321 and CVE-2023-46322, iTerm2: `x-man-page:` and `ssh:` links with characters that a shell interprets.
- CVE-2023-27985 and CVE-2023-27986, Emacs' `.desktop` file for mail: injection into a shell, and into Lisp. The first is put down to not following the Desktop Entry rules.
- CVE-2023-51385, OpenSSH: a host name with shell characters, put into a configured command.

**A click runs what it should open**
- CVE-2025-43929, kitty: a link to a local executable ran it without asking.
- CVE-2022-30190, Windows: a URL scheme reached a diagnostic tool that could be made to run code.
- A study opened URLs in many desktop programs: shares were mounted and programs on them run, with little or no warning. It advises a list of allowed schemes. <https://positive.security/blog/url-open-rce>
- CVE-2020-27748, `xdg-email`: a `mailto:` link silently attached a file.
- CVE-2019-12735, vim: opening a file was enough, as a line in it ran commands.

**Output drives the terminal**
- CVE-2003-0063, xterm, and CVE-2024-38396, iTerm2: output sets the title, asks for it, and the answer arrives as if typed.
- CVE-2022-41322, kitty: a notification from output, and a click on it, ran code.
- CVE-2026-41253, iTerm2: showing a text file was enough, given a file with a prepared name in the directory.
- Advice from a review of a dozen such faults: never send back text that the output chose, never hand such data to a shell. <https://dgl.cx/2023/09/ansi-terminal-security>

**Text that looks like something else**
- CVE-2021-42574: characters for writing direction show text in another order than it has. CVE-2021-42694: letters that look alike.
- Unicode advises showing such direction characters visibly. It advises against marking look-alike letters one by one, as that gives too many false alarms. <https://www.unicode.org/reports/tr55/>

**The wrong program answers**
- Android, 2011: 12 of 20 programs examined had an exploitable fault in their messages. A chooser helps only partly: a false program can take a confusing name, or be useful and become the default. <https://www.cs.columbia.edu/~nieh/teaching/e6998_s13/papers/interapp_mobisys2011.pdf>
- Private URL schemes: several programs can claim one, and it is unclear who gets the message. <https://www.rfc-editor.org/rfc/rfc8252>

## 6. Advice on rules

- **First match** is what the plumber, vim and kitty use, and all three say: the specific before the broad. A reader can follow it from top to bottom.
- **Best match** (MIME types, Launch Services) needs an order among types and tie-breakers, and Apple's ends in "unspecified". Among patterns there is no natural "more specific".
- **Existence as a test** (acme, iTerm2, VS Code) removes most false matches, better than a cleverer pattern.
- **Why did nothing happen?** `git check-ignore -v` prints file, line and pattern of the rule that decided, and with `-n` also the names that no rule matched. <https://git-scm.com/docs/git-check-ignore>
- `udevadm test` runs an event through the rules as a simulation and prints what it does. <https://man7.org/linux/man-pages/man8/udevadm.8.html>
- Fuchsia is the example to avoid: the reason is in a log, and the caller sees only that it failed.
- **Waiting for a program that starts:** D-Bus and `plumb client` hold the message. systemd makes the socket before the program, so what is sent early waits in its buffer. <https://0pointer.de/blog/projects/socket-activation.html>
- systemd keeps what is pending if the service exits, for the next start, and has a switch to drop it. <https://www.man7.org/linux/man-pages/man5/systemd.socket.5.html>
- A limit is needed: Services have one, D-Bus notes the lack of one.

## What to take, and what to avoid, from sections 2 to 6

| Take | Why |
|---|---|
| First match, in the order of the file (plumber, vim, kitty) | One can read why a rule won. The names and syntax of plumb(6) stay |
| `click`, and all `matches` agreeing on one piece | Pointing is enough, and the program that sends needs no patterns |
| A test that the file exists before `edit` is chosen | Removes most false matches, such as `12:30` or `host:80` |
| Line **and** column in the standard rules, `:12` and `:12:5` | Rust's compiler prints both, and the example rules of the manual know only the line |
| One stated meaning of "column", with acme converting | vim needs two kinds, and Rust counts characters (unverified) |
| The directory of the window in each message, kept up to date by the shell's `cd` | Without it relative names fail or are ambiguous (VS Code, iTerm2, `awd`) |
| A list of source directories for names that aren't found | `stack` and `db` may print paths of the machine that built the program. Emacs and vim have such a list |
| Arguments of `start` and `client` as a list, one variable to one argument, expanded once | Desktop Entry has it so, and it removes the whole class of quoting faults |
| File names that go to a command made absolute | They then begin with `/` and can't be an option. It also works for programs that don't know `--` |
| An error string to the sender, shown to the user by whoever sent it | The paper relies on it. A window needs a place for that text |
| A dry run in `plumb`: which rule set, at which file and line, what it sets, what it would start, and else the pattern at which each set failed | Nothing of the kind was found in the plumber's manuals; `git check-ignore -v` and `udevadm test` show how |
| A new rules file checked whole, the old rules kept if it is wrong, with the line in the error | A typing fault shouldn't leave the user without rules |
| `client` holds the message up to a deadline and a fixed number; if the program ends or the time runs out, the message goes and the user is told | D-Bus lacks the limit. Without one, a program that crashes at start leaves a message for ever |
| Several messages for one port while it starts: start once, queue the rest | Otherwise three fast clicks give three editors |
| acme: the plumber first, its own search if nothing matches | A click then always does something. It is what users describe for newer acmes |

| Avoid | Why |
|---|---|
| Rules that give text to a shell, also as an "advanced" case; show no such example | The wiki's own trick does it, and CVE-2014-9622, 2023-46321 and 2023-27985 are that fault. Who wants a shell writes a script that gets arguments |
| Any plumbing caused by output alone. Only a click or a command sends | That is the line between a link and CVE-2003-0063 or 2024-38396 |
| A standard rule that executes the file clicked on | CVE-2025-43929. Files go to the editor or a viewer |
| NUL, newline, other control characters and direction characters in what a rule matches as a file name or URL | CVE-2026-123014 and CVE-2021-42574. Refuse with a reason, don't clean up: cleaned text is another name |
| OSC 8 or other hidden targets, for now | The text shown is then the target. If it comes later: show the target, known schemes only, compare the host |
| Asking on each click | The click is the user's choice, as the portals see it, and opening in an editor is harmless. Ask only where a rule would run or send something |
| Best match, priorities as numbers, types that inherit | More to explain, and ties remain |
| A menu of destinations in the first version | The paper did without. `plumb -d` names a port already |
| Programs that add rules by themselves | A false program would catch messages, as on Android. The rules are the user's file |

## 7. The design for r9

**Reviewed on 2026-12-30, `reviews/M21-design.md`.** Each "Change" there holds where it differs from this section. No code of T2 or T4 is written before they are worked in here. The main ones:

- The plumber is one process that never waits: a child matches a message, with a limit of time, and mounts `/mnt/plumb` for what it starts. So T3 keeps writes waiting too.
- `acme` sends from a process of its own. It looks for files itself first, then sends, then looks for the text.
- The limit of messages is for each reader, and one that doesn't read stops nobody else.
- A rules file is read by the plumber after one `include`, so that its faults can be told.
- `add` splits its argument before variables are put in, so that a message can't bring attributes of its own.

### 7.1 What there is

- `lib/regexp` has groups and the search from a place. `lib/ninep` and `lib/fileserver` do the protocol, but `lib/fileserver` answers each request before the next. `lib/acme/src/server.rs` keeps reads that wait; that part becomes common.
- The windows' menu for text is a script, `/rc/bin/textmenu`, which is given the window's number. `wctl` does `cut`, `snarf` and so on. A window has no `wdir`.
- `acme` looks up files with `name:line` and texts by itself.
- `stack` prints names and offsets, no files or lines. A panic's message has `file:line:column`, with the path that the compiler was given.

### 7.2 Messages and files

- As `plumb(6)` and `plumber(4)`: the six lines, `send`, `rules`, a file for each port, a copy for each reader. So the pages of Plan 9 hold, and programs for it can be ported.
- A read of a port gives at most what is left of **one** message, and the next read goes on, as in Plan 9.
- A message has at most 64 KiB. A reader has at most 32 that it hasn't fetched, and a port keeps at most 32; the sender gets an error then. A kept message is dropped after 30 seconds, as a click from before isn't wanted later.
- The write to `send` fails with the reason: no rule fits, no such port, the program can't be started. Whoever clicks sees it (7.4).
- **"Why did nothing happen?"** Plan 9 has nothing for that. `plumb -n` sends a message as a trial: it says which set takes it, by file and line, what it would send or start, or else the pattern at which each set failed. A file `log` has the same of the last messages.
- While a program starts, more messages for its port wait with the first, and it isn't started again. They go by the 30 seconds and not by the end of what was started, as `window` may end while the program in it has yet to open the port. `log` says so.

### 7.3 Rules

- The language is Plan 9's, so that rules can be taken over. Differences:
  - A set works on a **copy** of the message, so that one that fails has changed nothing.
  - The search around a click starts at most 4 KiB before it.
  - `$0` and the like stand for one argument each and are put in once; what they hold isn't looked at for more variables.
  - A piece with a control character, or one that changes the direction of writing, fits no pattern for names. It is refused with the reason and not cleaned, as a cleaned name is another name.
  - Errors in the file are told with their line, and the rules from before stay in force: a new file is taken as a whole or not at all.
- They are read from `$home/lib/plumbing`, else from `/lib/plumb/basic` of the boot archive. `include` looks in `/lib/plumb`.
- The rules that come with r9: `file:line:column` as Rust writes it, `file:line`, each only if the file is there, `file:/text/` and other addresses of `acme`, a file or directory, a page by `ls(1)`, and a panic's line. No web, mail or pictures: nothing in r9 shows them yet. `page` and the net bring their own rules later.
- **No rule that comes with r9 gives text to a shell.** The page says how to pass it as an argument instead. Before an operand that comes from the message, `--` is put where the program takes that; a file name goes in as `$file`, which is whole and so begins with `/`.

### 7.4 Who sends

- **`plumb`**, the command, as in Plan 9.
- **A window**: `textmenu` gets `Plumb`, and `wctl` a message `plumb`. `wsys` makes the message, as only it knows the text and the click, and writes it to `/mnt/plumb/send` in a process of its own, so that a plumber that waits doesn't stop all windows.
- What has to be new for it is `wdir`: a file of each window, which `rc` writes at a `cd`, as in Plan 9. The other way, to ask `/proc/n/fd` for the directory of the window's program, is wrong as soon as another program is in the foreground.
- An error comes in a small window at the mouse, as `textmenu` does it for paste.
- **`acme`**, button 3, as in Plan 9: first the plumber, then by itself. **An open file of `acme`, and a text to look for, must not get slower**: `acme` looks first whether the word is a file that it has open, and sends only then.
- **`stack` and `db`** send nothing. They print lines that can be clicked: with M17-T13 each line ends in `file:line`.

### 7.5 Who receives

- **`acme`** reads `edit` while it runs. A message opens the file at its address, or shows the window that has it. If two of them run, both would open it; the plumber can't tell which is meant. So only the first `acme` opens `edit`, and the others say nothing.
- **A place with a column**, `addr=12:5`, is new for `acme`: line 12, the fifth character. Its own button 3 takes it too. Rust's column is looked up before that is built.
- When none runs, the rule starts `window acme`, and keeps the message (`plumb client`).
- `man`, by a `start` rule: `window` with the page.

### 7.6 Lines and sources

- A click on a line of a stack opens the file only if the line names one. That is M17-T13: 15 to 23 % larger programs, or a file of lines beside each on the card. It was left to be decided after M17-T4.
- **The sources aren't on the card.** A path such as `lib/rc/src/shell/mod.rs` is from the root of the repository. So the card needs `/src`, and a rule looks there for a name that isn't found from the directory: `arg isfile /src/$1`. More such directories are more sets, which the user can add.
- r9 can't compile yet, so the sources there are to read. They are of the build only if the card is made from it; `init` compares the build already and says so when they differ.

### 7.7 Where it runs

- One plumber for each user, started before the windows: by the profile, as in Plan 9, or by `winstart`. It posts `/srv/plumb.user`, for mounts only, and is mounted on `/mnt/plumb`.
- `/mnt` is taken today by who mounts `wsys` there, as `textmenu` does, and that would hide `/mnt/plumb` for the script. The scripts mount on `/mnt/wsys` instead; both names are made by the root device.
- Each window has a name space of its own, from that of `wsys`. The plumber sees only its own. A file in a mount of a window isn't found, as in Plan 9; the error says which name was looked for, and the page says why.
- A program that the plumber starts gets a clean note group and `/dev/null` as input. What it prints goes to the window that `window` gives it, or to `log`.

### 7.8 What it needs of M20

- **An owner**: the plumber runs programs as its user. Who may write to `send` runs programs as that user, as far as the rules let them, and who may write `rules` runs any. So the attach is refused to others, and the files are 600. Until M20 everybody can do both, as everybody can do all.
- **Posts for mounts only** (M20-T4), or another program can speak to it before it is mounted.
- `login` starts a plumber for its user, and the end of the login ends it. `none` has none: a program that isn't trusted must not reach the owner's. The clean name space of `none name` does that, if `/lib/namespace` doesn't mount it.
- M21 doesn't have to wait for M20. Built before, it is as open as all else is.

### 7.9 What can go wrong

- **Text on the screen comes from anybody**: a file name, a server, a program's output. A click must do nothing that can't be undone. So the rules that come with r9 open and show, and start nothing else.
- Only a click or a command sends. No output of a program makes a message by itself, and there are no links whose target isn't the text that is shown.
- A name in a message can have any byte but a newline in the fields. What goes to a terminal, `log` too, is shown with control characters replaced.
- A rule file is as good as a program. `include` takes only whole names, and names under `/lib/plumb`, not from the directory that the plumber happens to be in.

## 8. Subtasks

| # | What | Depends on |
|---|---|---|
| T1 | `lib/plumb`: messages, packed and read in pieces; attributes; fuzzed | |
| T2 | `lib/plumb`: rules, the match around a click, the actions; a table of cases from this sheet before the code | T1 |
| T3 | The part of `lib/acme` whose reads wait, made common | |
| T4 | `plumber`: files, ports, kept messages, limits, `log`; `plumb`, the command, with `-n` | T2, T3 |
| T5 | The rules of r9, `/lib/plumb`, pages | T4 |
| T6 | `wdir`: `wsys` and `rc`; `/mnt/wsys` for the scripts | |
| T7 | `Plumb` in the windows' menu | T4, T6 |
| T8 | `acme`: sends with button 3, reads `edit` | T4 |
| T9 | `/src` on the card, and a click on a panic and on a stack | T5, M17-T13 for the stack |
| T10 | The start, with the windows; the board | T7, T8 |

T1, T2, T3 and T6 can go side by side. A desktop check: a click on `x.rs:12:5` in a window has `acme` show line 12; the same with no `acme` running; and with a name that isn't there, which says so.

## 9. Decisions for the user

**Decided on 2026-12-30: all as recommended** (decision 85).

1. **Plan 9's messages, files and rules, with the changes of 7.2 and 7.3.** Recommended: what is written for Plan 9 goes on working, and what surprised people there is mended. The other way is a smaller form of our own, such as a table of endings and programs: simpler, and less.
2. **No rule that comes with r9 starts anything but `acme` and `man`, and none uses a shell.** Recommended, as text on the screen comes from anybody. You can write others for yourself.
3. **The sources of r9 on the card, under `/src`**, so that a click on a panic or a stack opens the place. Recommended, for the card only and not for the core in memory. They are only to read, as r9 can't compile yet. The Rust files are about 9 MB today, with those of the kernel and the tests.
4. **File and line in stacks (M17-T13)**, which was left open: without it a click works on the message of a panic, and not on the lines of a stack. Recommended: yes, as a file beside each program on the card if its size hurts in the programs.
5. **Before M20 or after?** Recommended: after its T4, as M20 is planned next. Built first it would work as well, and be as open to every program as all is now.
6. **The menu gets a sixth item, `Plumb`**, as in Plan 9, and `acme` sends with button 3. Recommended. The other way is a click with a key held down in any window, without the menu: quicker, and one has to know it.

## 10. Not verified

- Nobody has reviewed section 7 yet.
- Whether `acme` in Plan 9 is slower with a plumber was not looked at.
- That the author of the paper wrote about the plumber later: nothing of his was found, only comments by users.
- That Rust's compiler counts columns in characters, and what `stack` of r9 prints as path: not looked up.
- Line and column in the rule files of Plan 9 from User Space, and ripgrep's link formats: from search results; the files weren't opened.
- What `xplumb` and `halfwit/plumber` do in detail: one page had only a line on it, the other gave 404.
- A plumber for Sway or for wmii, and a plumber **server** in Go: not found in a few searches, which doesn't show that there is none.
- That vim's and Emacs' positions move along when the file is edited: known from memory, not on the pages read.
- Why OpenURI refuses `file:`: the page gives no reason. That a sandboxed program could otherwise name files it can't see is my inference.
- How Fuchsia keeps requests until the provider runs: its page doesn't say.
- iOS on several programs with one URL scheme: Apple's page was empty for the tool; RFC 8252 is cited instead.
- The CVE records were read, not the reports behind them. No fault was tried out.

## 11. Sources of sections 2 to 6

- **Plan 9:** the paper, the acme paper, `sys/man/6/plumb`, `sys/man/4/plumber`, the wiki page on plumbing.
- **Plan 9 from User Space:** plumber(4), plumb(1), plumb(3), plumb(7), acme(1), 9term(1), intro(4).
- **Desktops:** the freedesktop specifications for desktop entries and MIME applications, the D-Bus specification, xdg-open, two portal pages, Flatpak's page on permissions, xdg-activation; Apple on Launch Services, Services, type identifiers, NSDataDetector; Microsoft on verbs, launching, shortcut menus, URI schemes; Android on intents; Fuchsia on protocols, two pages; Haiku's user guide and BMimeType.
- **Editors and terminals:** kitty (hints, open actions, configuration), iTerm2 (profiles, escape codes), WezTerm, tmux(1), VS Code (terminal basics, shell integration), Emacs (compilation, FFAP, security), vim quickfix, the OSC 8 text, Ghostty on OSC 8, st's patch page.
- **Security:** CVE records for the numbers above, dgl.cx, positive.security, <https://vin01.github.io/piptagole/escape-sequences/iterm2/hyper/url-handlers/code-execution/2024/05/21/arbitrary-url-schemes-terminal-emulators.html>, Electron's notice (in a search result), Chin and others 2011, RFC 8252, UTS 55, POSIX chapter 12.
- **Rules and starting:** git check-ignore, udevadm(8), systemd.socket(5), the article on socket activation.
- **Users:** a blog on plumbing rules, comments on Hacker News.
