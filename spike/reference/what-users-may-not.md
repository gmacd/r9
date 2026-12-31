# What a user may no longer do once r9 checks permissions

For the user to read before the round that turns the checks on (M20-T9 and T10). The details are in `users.md`, `device-files.md` and `permissions.md`.

**You, as `r9`, the host's owner, on your own machine:** nearly nothing changes. You have the screen, the sound, the disks and USB, and every program that you start has them too. `nologin` on your card means that nobody asks for a password.

What does change for you:

- Your files on the card must be given from `none` to `r9` once, by hand, after a copy of the card. Until that is done you can't write them.
- **The step for your card.** Your files are `none`'s today, and the directories are open to everybody. One command gives the whole card to you. You type it yourself, once, on the PC, with the card in its reader and after a copy of it, as r9 uses the card whenever it runs from it. `/dev/sdX` stands for the card:
  - `cargo xtask give r9 /dev/sdX` changes nothing. It says how many files would become yours, how many of those others can write now, and under which name an `/adm` that is there would be kept.
  - `cargo xtask give --write r9 /dev/sdX` does it. All files become yours, whoever they say they belong to, as anybody could set that. Nobody else can write any of them afterwards, so a file or directory that was open on purpose has to be opened again with `chmod`.
  - `/adm` is made new. It has the users, the groups and the passwords, and belongs to `adm`: whoever could write there could give themselves any group, and so your files. It says that you own the machine and need no password. An `/adm` that is there is kept as `/adm.old`, which only you can read.
  - It works on an image too, so you can try it on the copy first. In r9 `diskfs -o` and `diskfs -O` do the same to a disk that isn't in use.
  - It ends with a look at each file, and is an error if one is still another's or open to others.
  - If the power goes in the middle, type the same command again. Until it has ended the card has no `/adm`, and so doesn't pass for done.
  - Done again on a card that is done, it does all of it again: passwords and groups that you have set since are then in `/adm.old` or `/adm.old1`, and no longer count.
- A file whose mode says that you may not write it can't be written. Today the mode is only shown. You can change the mode of your own files, with `chmod`.
- Files that belong to somebody else, `adm`'s for example, are only as open to you as their mode says. For a repair you start `diskfs -a`, which checks nothing.
- Nobody can give a file to another user, not even you, but with `diskfs -a`. To a group you are in, you can.
- A script or program in `/tmp` runs only if its mode says so: after `echo ... >/tmp/x` you type `chmod +x /tmp/x`, or `rc /tmp/x`. So it will be on the card too, once the checks are on there.
- Commands from the current directory need `./` when a command in `/bin` has the same name, as `/bin` comes first in `$path`.

**Another user of the machine, with a login:**

- has no screen, mouse, keyboard or sound of the machine, and no disk or USB device by itself. They work at the serial console, or in a window that you have opened for them. So `wsys`, `doom`, `acme`, `tone`, `prep` and `diskfs` don't run for them outside a window;
- can't set the clock, the watchdog or the name of the host's owner, and can't halt the machine;
- can't end, stop, debug or read the memory of your programs, or send them notes. They can see that they run, and with which arguments. So no password belongs in an argument;
- can't take away or replace what you have posted in `/srv` or named in `#g`;
- reads and writes your files as far as their modes allow others.

**A program that you start with `none`,** because you don't trust it:

- has all these limits, and owns nothing: of the files that it makes on a disk it can later only do what their mode gives to everybody;
- can still read what is typed at the console where it runs, and take `^C` there. Run such a program in a window of its own;
- can still use up memory, processes and the time of the machine.

**What isn't protected at all:** whoever has the card in their hand reads it, as nothing on it is encrypted.
