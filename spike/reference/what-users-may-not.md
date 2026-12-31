# What a user may no longer do once r9 checks permissions

For the user to read before the round that turns the checks on (M20-T9 and T10). The details are in `users.md`, `device-files.md` and `permissions.md`.

**You, as `r9`, the host's owner, on your own machine:** nearly nothing changes. You have the screen, the sound, the disks and USB, and every program that you start has them too. `nologin` on your card means that nobody asks for a password.

What does change for you:

- Your files on the card must be given from `none` to `r9` once, by hand, after a copy of the card. Until that is done you can't write them.
- The directories on your card are open to everybody today. The step that gives the files to you closes them too, and makes `/adm` new, which has the users, the groups and the passwords. The card isn't in use meanwhile, so nobody can act in between. It belongs to `adm`, and nobody else may write there: whoever could, could give themselves any group and so your files. The command first only says what it would do. If the power goes in the middle, you run it again. An `/adm` that is there already is kept, under a name that the command prints. It comes with T9, for you to type, with a check at the end that another user is refused.
- A file whose mode says that you may not write it can't be written. Today the mode is only shown. You can change the mode of your own files, with `chmod`.
- Files that belong to somebody else, `adm`'s for example, are only as open to you as their mode says. For a repair you start `diskfs -a`, which checks nothing.
- Nobody can give a file to another user, not even you, but with `diskfs -a`. To a group you are in, you can.
- A script or program in `/tmp` runs only if its mode says so, or else `rc` says `file is not executable`. After `echo ... >/tmp/x` you type `chmod +x /tmp/x`, or run it as `rc /tmp/x`. So it will be on the card too, once the checks are on there.
- Commands from the current directory need `./` when a command in `/bin` has the same name, as `/bin` comes first in `$path`.

**Another user of the machine, with a login:**

- has no screen, mouse, keyboard or sound of the machine, and no disk or USB device by itself. They work at the serial console, or in a window that you have opened for them. So `wsys`, `doom`, `acme`, `tone`, `prep` and `diskfs` don't run for them outside a window;
- can't set the clock, the watchdog or the name of the host's owner, and can't halt the machine;
- can't end, stop, debug or read the memory of your programs, or send them notes. They can see that they run, and with which arguments. So no password belongs in an argument;
- can't take away or replace what you have posted in `/srv` or named in `#g`;
- reads and writes your files as far as their modes allow others.

**A program that you start with `none`,** because you don't trust it:

- has all these limits, and owns nothing: of the files that it makes, on a disk or in memory, it can later only do what their mode gives to everybody;
- can still read what is typed at the console where it runs, and take `^C` there. Run such a program in a window of its own;
- can still use up memory, processes and the time of the machine.

**What isn't protected at all:** whoever has the card in their hand reads it, as nothing on it is encrypted.
