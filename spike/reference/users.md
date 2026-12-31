# Users and permissions: a review for M20

Written on 2026-12-30 for `milestones/M20.md`. Sections 1 and 7 to 10 are by one agent, from the manuals and sources of Plan 9 and 9front and from r9 at 947f7a0; sections
2 to 6 and the two tables after them by another, from manuals, papers and specifications. All in our own words. No source of Linux was opened. **Unverified** marks what is from memory or was not found.

A third agent read section 7 as an attacker (`../reviews/M20-design.md`), and it was changed after that.

In short:

- A user is a name, as in Plan 9. The kernel keeps one for each process, and writes it into each attach that it sends to a server.
- One user, the host's owner, has the devices and may become another user. Everybody may become `none`, who may do least. There is no setuid.
- Each server checks for itself. The kernel checks its own files, by one function.
- **Today everybody is `none`**, and so is each file on a card that exists. That has to change before `none` can mean "nobody".
- **A server can believe the name only if nobody but the kernel speaks to it.** Whoever opens a posted connection that isn't mounted yet can send any name. Tried in QEMU: the file that was made belonged to the forged user.
- A mount keeps the user who made it. So a login makes a new name space, or the new user would go on as the old one.

## 1. Plan 9 and 9front

**In the kernel**
- A process has a user name, which a fork copies. No number stands for it. `/dev/user` reads it.
- `/dev/hostowner` names the host's owner. The first process has that name. Who writes it must have it already; the owner's processes, and with them the writer, are renamed.
- Anybody may write `none` to `/dev/user`, and nothing else. There is no way back.
- `cap(3)`: the host's owner writes the hash of a one-time secret that names an old and a new user. A process of the old user that knows the secret becomes the new one. The
  hash lasts a minute. So a server can run as `none`, and become the user that has proved who it is to another program, which alone is trusted.
- A device's file is checked at open. Its owner has the first three bits of the mode, the host's owner the middle three, everybody else the last three, and only one of the three counts.
- The host's owner is asked for by name, not by mode: to restart the machine, set the clock, raise a priority above normal, and to change what others own.
- An open file stays open, whoever its process becomes and whoever gets it.

**`/proc`**
- The directory and files of a process are its user's. The host's owner has the group's rights there.
- `none` can't open what lets it control or look into another process, not even one that is `none` too, unless it is also the host's owner. 9front lets `none` note its own note group.
- `private` in `ctl` closes the memory to everybody, also to the user. It can't be taken back, but an exec does. In 9front it closes the registers too.
- Notes to other users' processes are refused by the mode of the file, not by a rule of their own.

**`/srv`**
- A name has the user who made it and the mode it was made with, which the open checks. Who can open it has the connection itself.
- Only that user and the host's owner change or remove it. Plan 9 lets others remove one that everybody may write; 9front doesn't, and has directories there too.

**Servers**
- The attach has the user's name, written by the kernel from the process that mounts. All that is done by that mount later counts as that user's, whichever process does it.
- With a proof: an `auth` first, whose file both sides talk through, and the attach names it. 9P says nothing of the proof itself. A server that wants none refuses the `auth`.
- 9P's rule (`intro(5)`): the owner may do what any of the three groups of bits allows, a member of the group what the group's or the others' allow. The old local file server does so. The
  newer one of 9front takes only the first that fits, so an owner can be shut out by a mode such as 077. Plan 9 is our reference here.
- `stat(5)`: the owner or the leader of the group changes mode and mtime. The owner gives a file to a group that they are in; a leader moves it between groups that they lead. The name needs write
  permission in the directory. **Nobody changes the owner**, except while a file system is set up.
- `/adm/users`: a line for each user, `id:name:leader:members`. A user is a group too. Without a leader every member is one. The file is the user `adm`'s, and is changed through the server's console.
- `none` attaches without proof. Fossil wants that some other user has attached on the connection before, unless told otherwise. The user table can say who may not attach at all.
- One server of 9front has a group for guests, who have none of the rights of others but to walk through directories.
- All of them can turn the checks off, to mend a file system.
- `ramfs` doesn't read `/adm/users`. Each user leads a group with their own name.

**Start and login**
- On a terminal the person who starts the machine is asked for a name and becomes the host's owner, and the shell runs as that user. On a server the console asks for the machine's password before it gives a shell.
- `login` checks a password with an authentication server, changes the user, and **builds the name space anew** from `/lib/namespace`, for the reason above.
- `factotum` keeps the keys of a user and does the proofs, so that no other program has them.
- A new user has to be put into the user table, and `newuser` makes their home.

Files read: `sys/man/3` cap, cons, proc, srv; `sys/man/5` 0intro, attach, stat; `sys/man/6` users; `sys/man/8` init, newuser, fossilcons, kfscmd, and hjfs in 9front; `sys/man/4` factotum, kfs, and cwfs in 9front; `sys/man/2` auth. Sources in
parts: `sys/src/9/port` auth.c, dev.c, devcap.c, devmnt.c, devproc.c, devsrv.c; `sys/src/9/boot`; `sys/src/cmd` ramfs.c and disk/kfs; 9front's hjfs.

## 2. QNX

**Who a process is**
- A process has real, effective and saved user and group ids, and supplementary groups. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/c/connectclientinfo.html> (the three kinds of ids: from a search summary of that page's family)
- Advice: after the start each service runs under a user and group of its own, none as root. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.security.system/topic/manual/user_ids.html>

**Abilities**
- What root may do is split into about 70 abilities. Each process has **two sets**: one counts while its effective id is 0, the other while it isn't. By default the first has everything. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.security.system/topic/manual/abilities.html>
- An ability can be limited to ranges, for example of physical addresses or user ids. (same page)
- It can be allowed, denied and locked. A locked one can't be changed again. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/p/procmgr_ability.html>
- `exec` and `spawn` don't pass abilities on unless told to; `fork` copies all. The manual warns that an ability both allowed, locked and inherited is almost always a hole. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.prog/topic/process_Ability_inheritance.html>
- A server can define abilities of its own by name. The kernel need not know what they mean. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.prog/topic/process_Ability_creating.html>

**How a resource manager checks its client**
- The message carries a connection number. With it the server **asks the kernel** for the client's pid, ids and groups. The manual's example is to do so when an open request comes. (connectclientinfo page)
- A library function then compares them with owner, group and mode of the resource. Root passes. Otherwise exactly **one** class decides: an owner whom the owner bits refuse isn't helped by the bits for others. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/i/iofunc_check_access.html>
- One helper does the whole check of an open or a create, so each server doesn't write its own. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/i/iofunc_open.html>
- A list of groups can come back cut short if the server's buffer is too small. (connectclientinfo page) A newer call returns them all. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/c/connectclientinfoext.html>
- An ability is to be tested only when the request needs it, not in advance, or the tools that record what a program needs learn too much. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.lib_ref/topic/c/connectclientinfoable.html>

**Security policies**
- A file gives each long-lived process a type, and rules say which abilities a type has, which paths it may serve and to whose channels it may connect. There is no default policy; a tool proposes one from what it saw running. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.security.system/topic/manual/using_security_policies.html>
- The manual calls this safer and less error-prone than a program that drops its own abilities. (procmgr_ability page)

**Login**
- `login` checks name and password, sets ids and directory, clears the environment but for a few variables, and starts the shell. Root can skip the password with an option. It must be setuid. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.utilities/topic/l/login.html>
- Hashes are in `/etc/shadow`: SHA-256 or SHA-512 with a salt and 4096 iterations by default. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.user_guide/topic/accounts_etc_shadow.html> That is far below today's advice, see below.
- An empty password field means "no password needed" or "can't log in", depending on another component's option. <https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.user_guide/topic/accounts_etc_passwd.html>

## 3. Linux

**Ids**
- Real: who owns the process. Effective: most checks. Saved: to return to after dropping. Filesystem: files only. Plus groups. `fork` copies them. <https://man7.org/linux/man-pages/man7/credentials.7.html>
- The filesystem id was made for a user-level NFS server that had to act as its client without being open to the client's signals. The reason is gone since Linux 2.0, and the manual says not to use it. <https://man7.org/linux/man-pages/man2/setfsuid.2.html>
- A process's credentials are one record that is never changed, only replaced, and only by the process itself. An **open file keeps the credentials of who opened it**; a network filesystem shows those to its server, whoever reads or writes later. `Documentation/security/credentials.rst`, <https://docs.kernel.org/security/credentials.html>
- For files too exactly one of owner, group and other decides. <https://man7.org/linux/man-pages/man7/path_resolution.7.html>

**setuid and its problems**
- The program file's owner becomes the effective and saved id at `exec`. It is ignored if the file system is mounted so, if the process is being traced, or under `no_new_privs`. <https://man7.org/linux/man-pages/man2/execve.2.html>
- *Setuid Demystified* (2002): the calls that change ids are badly designed and differ between systems. One call drops rights for good or only for now, depending on who calls it, and returns the same success. Groups must be dropped before the user. Check afterwards that the way back is closed. <https://www.cs.ucdavis.edu/~hchen/paper/usenix2002.pdf>
- The caller controls the environment, arguments and descriptors of a more powerful program. In 2021 `pkexec` could be made to run any code through its argument count and environment (CVE-2021-4034). <https://cveawg.mitre.org/api/cve/CVE-2021-4034>

**Capabilities**
- Root's power in pieces, five sets for each thread, with rules for how they change at `exec`. One of them, for administration, collected so much that the manual itself calls it the new root. <https://man7.org/linux/man-pages/man7/capabilities.7.html>

**no_new_privs**
- A bit that is inherited and can't be cleared: no `exec` gives more than the caller had. It replaced many special cases around setuid. `Documentation/userspace-api/no_new_privs.rst`, <https://docs.kernel.org/userspace-api/no_new_privs.html>

**User namespaces**
- Id 0 inside has full rights over what belongs to the namespace and is an ordinary user outside. Ids without a mapping show as 65534. Ids sent over a local socket are translated for the receiver. Setuid files whose owner has no mapping lose the effect. <https://man7.org/linux/man-pages/man7/user_namespaces.7.html>

**Other processes' memory**
- One rule serves tracing and the sensitive files of `/proc`: **all three** user ids and group ids of the target must be the caller's, and the target must not have been marked closed. A capability overrides it. <https://man7.org/linux/man-pages/man2/ptrace.2.html>
- `/proc/pid/mem` needs the stronger form of that check, for reading too. <https://man7.org/linux/man-pages/man5/proc_pid_mem.5.html>
- Yama: the same user is not enough reason. One broken program could read the keys in all the others. Its levels: as before; only descendants or a debugger the target names; only the administrator; nobody. `Documentation/admin-guide/LSM/Yama.rst`, <https://docs.kernel.org/admin-guide/LSM/Yama.html>

**How a server learns who its client is**
- `SO_PEERCRED`: the kernel gives the peer's ids **as they were at connect**. `SCM_CREDENTIALS`: ids with each message, which the kernel checks; only a privileged sender may state others. <https://man7.org/linux/man-pages/man7/unix.7.html>
- A pid is no identity, since it is used again. D-Bus offers a descriptor for the process instead and says why. Its list of groups is complete or absent, never partial. <https://dbus.freedesktop.org/doc/dbus-specification.html>
- **FUSE**: by default only the user who mounted a file system may enter it. Otherwise its server could watch the requests of others or let them hang. The server either checks permissions itself or asks the kernel to do it from the mode. `Documentation/filesystems/fuse/fuse.rst`, <https://docs.kernel.org/filesystems/fuse/fuse.html>
- **9P client**: the user name is a mount option, and the server may override or ignore it. `Documentation/filesystems/9p.rst`, <https://docs.kernel.org/filesystems/9p.html>

**Login, in outline**
- PAM separates four questions: is the account allowed, is it really the user, changing the password, and what a session needs. Programs ask a library and a file configures it. <https://man7.org/linux/man-pages/man8/pam.8.html>
- `agetty` has an option that logs one named user in without asking. It is set per terminal line, by the administrator. <https://man7.org/linux/man-pages/man8/agetty.8.html>

## 4. Newer systems and work

**Fuchsia**
- No ambient authority: a program reaches only objects it was given. No global file system either; each has a name space of its own. <https://fuchsia.dev/fuchsia-src/concepts/principles/secure>
- A handle names an object and carries rights. A copy can have fewer. <https://fuchsia.dev/fuchsia-src/concepts/kernel/handles> <https://fuchsia.dev/fuchsia-src/concepts/kernel/rights>
- File servers don't accept `..`; the client works it out. So a handle for a directory gives that tree and nothing above it. <https://fuchsia.dev/fuchsia-src/concepts/filesystems/dotdot>

**seL4**
- A server hands each client an endpoint with a **badge**, a number of the server's choice. The kernel delivers it with each message, and the client can't change it. <https://sel4.systems/Info/Docs/seL4-manual-latest.pdf> (4.2.1)
- Its white paper: a check by the caller's id makes each privileged program responsible for everything it is asked to touch. Name and right must come together. <https://sel4.systems/About/seL4-whitepaper.pdf> (chapter 4)

**The confused deputy** (Hardy, 1988)
- A compiler with the right to write its statistics was given the billing file's name for its output, and overwrote it. It had two authorities and no way to say which one it meant. A descriptor opened by the caller solves it. <http://cap-lore.com/CapTheory/ConfusedDeputy.html>

**Capsicum**
- After one call a process and its children can open nothing by a global name, only below directories they hold. It can't be undone. <https://man.freebsd.org/cgi/man.cgi?query=cap_enter&sektion=2>
- Rights of a descriptor can shrink and never grow; what is opened below a directory inherits its limits. <https://man.freebsd.org/cgi/man.cgi?query=rights&sektion=4>
- The authors note that it is hard not to leak descriptors or memory into a sandbox. <https://www.usenix.org/legacy/event/sec10/tech/full_papers/Watson.pdf>

**OpenBSD**
- `pledge`: a program states which groups of calls it will still need; anything else kills it. <https://man.openbsd.org/pledge.2>
- `unveil`: only the named paths stay visible. An `exec` starts without these limits. <https://man.openbsd.org/unveil.2>
- `doas`: a short rule file (who, as whom, which command); the last match wins and no match refuses. <https://man.openbsd.org/doas.conf.5>
- Passwords are checked by **separate small programs**, one for each method, that answer yes or no. <https://man.openbsd.org/login_passwd.8> <https://man.openbsd.org/authenticate.3>

**Landlock**
- Any process can limit itself and its descendants, without privilege. Some rights are fixed to the descriptor at open and stay with it when it is passed on, even to a process without limits. `Documentation/userspace-api/landlock.rst`, <https://docs.kernel.org/userspace-api/landlock.html>

**Genode**
- Holding a capability is the right; the kernel only passes it on. When the owner destroys the object, all references vanish. <https://genode.org/documentation/genode-foundations/24.05/architecture/Capability-based_security.html>

**Redox**, the nearest relative: Rust, servers in user space, names by scheme
- The kernel puts the caller's effective uid and gid into each request to a server. The stated aim is to replace that by descriptors. <https://www.redox-os.org/news/kernel-11/>
- March 2026: name spaces moved from the kernel to a server, and both the name space and the current directory are descriptors now. An open below a descriptor can refuse to leave it. <https://www.redox-os.org/news/nlnet-cap-nsmgr-cwd/>
- Privilege is given by a server, listed as `sudo`. <https://doc.redox-os.org/book/schemes.html>

**Android** gives each app a user id of its own, so the old checks separate programs instead of people. <https://source.android.com/docs/security/app-sandbox>

**Without setuid**
- s6: a server runs as the powerful user, the kernel tells it who connects, and it does the work or starts the command. The author's argument is that the command's surroundings come from the server, not from the caller. <https://skarnet.org/software/s6/localservice.html> Standard input and output are passed as descriptors; of the environment only variables that the server names. <https://skarnet.org/software/s6/s6-sudod.html>
- systemd's `run0` works the same way, with a fresh environment and a terminal of its own. <https://www.freedesktop.org/software/systemd/man/257/run0.html>

## 5. Passwords and login

**Where it is kept**
- The list of users is readable by all, the hashes in a second file only by the system. <https://man7.org/linux/man-pages/man5/shadow.5.html>
- A field that no hash can produce locks the password. An empty one lets the user in, though some programs refuse. (same page) Two meanings for "empty" are a trap, as at QNX.

**Which hash**

| Source, date | Advice |
|---|---|
| RFC 9106, September 2021 <https://www.rfc-editor.org/rfc/rfc9106.txt> | Argon2id. First choice 2 GiB, 1 pass; with less memory 64 MiB, 3 passes; both 4 lanes, 128-bit salt, 256-bit result |
| OWASP cheat sheet, no date, read 2026-12-30 <https://cheatsheetseries.owasp.org/cheatsheets/Password_Storage_Cheat_Sheet.html> | Argon2id with at least 19 MiB, 2 passes, 1 lane, or 7 MiB with 5. Then scrypt. bcrypt only for old systems. PBKDF2 where FIPS is required, 600,000 rounds with SHA-256 |
| NIST SP 800-63B-4, page dated 26 August 2025 <https://pages.nist.gov/800-63-4/sp800-63b.html> | Salted, slow, cost raised over time, at least 32 bits of salt. 15 characters if the password is the only factor. No rules on kinds of characters, no forced change, a list of refused passwords, a limit on failed tries |

- OpenBSD still uses bcrypt, and does the same work when the user doesn't exist, so that time tells nothing. <https://man.openbsd.org/crypt_checkpass.3>
- The Rust crate `argon2` works without `std` and without an allocator, under MIT or Apache. <https://docs.rs/argon2/0.6.0>

**A machine that nobody sits at**
- Log a fixed user in on a named line (`agetty`, above).
- OpenBSD marks each terminal as trusted or not. If the console is trusted, single-user mode gives a root shell without a password. <https://man.openbsd.org/ttys.5>
- Raspberry Pi OS has had no default user since April 2022: the first start asks, or a file on the boot partition gives name and hash. <https://www.cnx-software.com/2022/04/08/raspberry-pi-os-removes-default-pi-username-adds-experimental-support-for-wayland/> (a secondary source; Raspberry Pi's own page refused the fetch)
- UK law for connected consumer products: passwords are unique per product or set by the user, and not derived from a serial number. <https://www.legislation.gov.uk/uksi/2023/1007/schedule/1/made> An image with one known password for all would be the thing it forbids.

## 6. What goes wrong

**Checked at use instead of at open**
- Linux, 2012, `/proc/pid/mem`: anyone could open it, and the check came at write. The attacker made it the error output of a setuid program, which then wrote into its own memory. <https://lwn.net/Articles/476947/> (CVE-2012-0056)
- The repair: check at open, and tie the open file to the **memory of that moment**, not to the process. After an `exec` it still means the old memory. <https://www.openwall.com/lists/oss-security/2012/01/18/1>
- The same class a year later: a file opened by a weak process and written by a strong one (CVE-2013-1959). <https://cveawg.mitre.org/api/cve/CVE-2013-1959>

**Checked at open, and what that means**
- 9P says it plainly: permissions are checked at open, and later changes don't touch an open file. <https://9p.io/magic/man2html/5/open> So revoking needs something else, and a descriptor passed on passes the right on. That is meant.

**A race between check and use**
- To ask "may this user?" and then open by name is a hole, since the name can change in between. The manual says to open **as** that user instead. <https://man7.org/linux/man-pages/man2/access.2.html>
- polkit decided by pid. The process could become a setuid program before the check (CVE-2013-4288), or its pid could be used again, even with the start time compared (CVE-2019-6133). <https://cveawg.mitre.org/api/cve/CVE-2013-4288> <https://cveawg.mitre.org/api/cve/CVE-2019-6133>

**Servers that believe the client**
- NFS with plain ids: the RPC specification says this gives no security by itself, only if the network and the clients are secured otherwise. <https://www.rfc-editor.org/rfc/rfc5531.txt> (appendix A)
- So servers turn the client's root into nobody. <https://www.rfc-editor.org/rfc/rfc2623.txt> (2.5) By the same logic every other id can be claimed too (my conclusion).
- 9P has a place for proof: `Tauth` makes a file on which any protocol runs, and the attach then shows it. The protocol isn't part of 9P. <https://9p.io/magic/man2html/5/attach>

**Paths that leave the tree**
- QEMU's 9P server followed links out of the shared directory (CVE-2016-9602). <https://cveawg.mitre.org/api/cve/CVE-2016-9602> Linux later got an open that refuses to leave a directory. <https://man7.org/linux/man-pages/man2/openat2.2.html>

**Id 0 in a namespace**
- An id translated in one direction and not in the other gave access to files outside (CVE-2018-18955). <https://cveawg.mitre.org/api/cve/CVE-2018-18955>
- A setuid file copied from a mount where it had no effect to one where it had (CVE-2023-0386). <https://cveawg.mitre.org/api/cve/CVE-2023-0386>
- Dropping a group can **give** access, where the group was refused what others may do (CVE-2014-8989). <https://cveawg.mitre.org/api/cve/CVE-2014-8989>

## What to take, and what to avoid, from sections 2 to 6

| Take | Why |
|---|---|
| One user name per process, set by the kernel, inherited by `rfork` and `exec` | Linux needs four ids only because of setuid. Without it one is enough |
| The name goes with the Chan at attach, and rights are fixed at open | 9P's rule, Linux's open files, Landlock. Descriptors can then be passed on safely |
| `mem`, `regs`, `ctl`: owner checked **at open**, and `mem` holds the `Space` of that moment | The 2012 fault and its repair. M18's counted `Space` already allows it |
| Look again at the open `ctl` if the process has changed its user since | A login changes the user of a running process. Else an old descriptor controls the new user's process (my conclusion from the faults above) |
| One shared function for owner, group and other, in which one class alone decides, used by the devices, `ramfs` and `diskfs` | QNX has it in a library. Three copies would differ. It is easy to test on the host |
| The kernel sends the user's name at mount; a program can't choose it | QNX, `SO_PEERCRED`, seL4's badge |
| Keep `Tauth` and `afid` open: today "no authentication needed", an error that is well defined | This is the room for keys, and the protocol need not change |
| A process that changes its user can only go to `none` by itself; any other change goes through one trusted place | Dropping is always safe. One place to review, and later the place for passwords and keys |
| More rights through a server that starts the command, with only the descriptors handed over | s6, `run0`, Redox. It fits `/srv`, and needs no setuid bit |
| Login without a question only where the image says so by name, for example in the start configuration; a missing or damaged user file must **not** lead there | `agetty`, `ttys`. The gate stays automatic, and a fault doesn't open the machine |
| Users in a file all can read; hashes, when they come, in another | `shadow`. Nothing secret has to be moved later |
| Argon2id when passwords come, 19 MiB and 2 passes as a start, parameters stored with the hash, measured on the Pi 4 | RFC 9106 and OWASP. The parameters can rise without a new format |
| Tests that try what must fail: another user's `mem`, a passed descriptor, a forged attach, a refused owner whom "other" would allow | Each is a fault that really happened |

| Avoid | Why |
|---|---|
| A setuid bit on files | See above. `diskfs` should refuse or ignore such a bit from the start |
| Real, effective, saved and filesystem ids | Twenty years of faults, and no use without setuid |
| Capability sets as in Linux, abilities as in QNX, policy files | Much machinery for about 70 rights. The host's owner is enough for now. QNX's ranges are worth another look if drivers move out of the kernel |
| User namespaces | r9 has name spaces for each process without a second meaning of the user |
| Deciding by pid | Pids are used again |
| "May this user?" followed by an open by name | A race. The server does both in one step, under one lock |
| An empty password that means something | QNX and Linux both have two readings of it |
| A default password in the image | Known to all. Either ask at the first start or say openly that there is no login |
| Numbers for users in the protocol | Names are what 9P sends. NFS shows the trouble of keeping numbers equal on two machines |

**For later, not for M20:** a way for a process to give up opening new names for good (Capsicum, Landlock; Plan 9's `RFNOMNT` is a small form of it), and an open that can't leave a directory. Both fit r9 better than finer user rights.

## 7. The design for r9

### 7.1 Today

- No process has a user. `init` sets `$user` to `none`, and the home on a disk is `/usr/none`.
- The kernel's files are all `r9`'s, and their modes are shown but not checked. `sd` and `usb` say 660 or less, so they are right once somebody checks. `/env`, `fb`, `volume`, `mouse` and `kbd` are open to all.
- Anybody can end any program, read and write its memory (M17), and remove any name in `/srv`.
- The mount device sends `none` for everybody.
- `lib/fileserver` keeps the user of each fid and hands it to the tree with each change. `diskfs` stores uid, gid and muid by it. `ramfs` doesn't, and no server checks anything. A wstat may
  change the owner.
- Once a connection is mounted, or posted for mounts only, no process can read or write it. Before that, whoever opens it can.

### 7.2 Names

- A name has 1 to 27 bytes, as `diskfs` has room for: letters, digits, `_`, `.` and bytes above 127, and not `.` at the start. So no name is a path, a list or two words.
- Three have a meaning: the host's owner, whatever they are called; `none`; and `adm`, who owns `/adm`. The owner can't be called `none` or `adm`.
- `none` never counts as an owner. A file of `none` is open to what its mode gives to others, and no more.
- The kernel knows no groups. For its own files the host's owner has the group's rights, as in Plan 9.
- **One rule for kernel and servers**, that of `intro(5)`: who fits several sets of bits may do what any of them allows, and the owner has the group's bits also without being in the group. That is different from the table above, which follows Unix.

### 7.3 The kernel

**The user of a process**
- `Proc` has a user, which `rfork` copies and `exec` keeps. A Broken process keeps it too.
- `/dev/user` reads it. Anybody may write `none`. **The host's owner may write any name.** Neither can be undone. The writer's own process changes and no other.
- **The user who counts is the writer's at the write**, not the one who opened the file. The same holds for `/dev/hostowner`.
- The write fails while the process shares its descriptor table, its name space, its environment or its memory with another. Otherwise one that became `none` could bind over the owner's `/bin`. The look and the change are one hold of the process table, so that no fork comes between.
- It gives the process a new note group, and clears `hang`.
- It drops nothing else: **open files, mounts, the environment and memory of `#g` stay**. So by itself it protects from nothing; `login` and `none` do the rest (7.6).
- `/dev/hostowner` reads the owner. It can be written once, by the owner, and `init` always does, if only with the same name. All processes of the old owner get the new name.
- That takes the place of `cap(3)` for now. The host's owner could get a capability for any user anyway, so nothing is lost for a program that runs as the owner, as a login does. `cap(3)` is needed when a server that runs as `none`
  lets people in from the network; it can come then without a change to the rest.

**Files of devices**
- `device-files.md` has each file of each device, and counts where it differs from the table below.
- One function checks a file's owner and mode. It is called where a Chan is opened, created or removed, and not in each device, so that a new device can't forget it. Each device says who owns a file, and has no default for it.

| Files | Owner | Mode |
|---|---|---|
| `cons`, `null`, `zero`, `pid`, `ppid`, reading `time` | host's owner | all may use them |
| `consctl` | host's owner | all; `notegroup N` only for a process of the writer's user |
| writing `time`; `wdctl`; `crash` and `broken` of `/proc` | host's owner | the owner writes; in `crash` others see only their own records |
| `kbd`, `mouse`, `kbdin`, `mousein`, `fb`, `fbctl`, `fbmem` | host's owner | 600. In a window `wsys` serves its own |
| `audio`, `volume` | host's owner | 660 |
| `sd`, `usb` | host's owner | as today |
| `#d`, `#e`, pipes | who asks | as today |
| `#s`, `#g` | who made it | as the create says; the owner may remove |
| `#p` | the process's user | below |

T2 makes this table whole, with each file of each device, before its code.

**`/proc/n`**
- `status`, `args` and `ns` can be read by all, so arguments are public, and the page says so. All else by the process's user and the host's owner: `text`, `mem`, `regs`, `fpregs`, `ctl`, `note`, `notepg`, `fd`, `segment`, `syscall`, `noteid` and `members`, which asks this of every process with the memory.
- `none` may open those only if the other process is `none` too **and** in its note group.
- The check is made at open. `mem` then keeps the memory of that moment, as M18's counted `Space` allows: checking at use let programs of Linux be tricked in 2012 (section 6). All others that show or
  change the process fail once it has another user than at the open. A wait for a stop looks at the user again when it wakes.
- An open `mem` keeps the memory of a process that has ended, so a user may have only a few of them. T3 says how many.
- A note to a group goes only to processes of the sender's user, unless the host's owner sends it. `^C` comes from the console and needs no permission.

**`/srv`**
- A name has the user who made it, and the mode, which the create gives. It is checked beside what the Chan allows. Only its user and the host's owner remove it (S-16), and only its user writes the descriptor.
- **A Chan is posted once.** Today a second name for it can be made, and `ns` then prints that name, behind which its maker can put another server (tried).
- Of the 32 names, the 32 pipes, the 16 mounted connections and the processes, some are kept for the host's owner, so that they can still log in to repair. T4 says how many.
- A server's name for the kernel's own processes is the host's owner.

### 7.4 What a server can believe

The kernel writes the name into the attach, and a server believes it. That is right only if no program can write to the connection itself. Three ways:

1. **A post for mounts only.** Who makes the name says so with a bit in its mode. The write of the descriptor puts the bit on the **Chan**, so that it holds for every copy, and fails while somebody reads or writes it. From then on it can be mounted, and can't be read or written. The kernel already does that for a connection that
   is mounted; this makes it so from the start. `diskfs`, `ramfs` and `wsys` post that way (done, decision 87); `acme` posts nothing. Names that are pipes for other uses stay as they are. It also ends what was tried besides: a server ended by four bytes, or a mount kept waiting by half a message.
2. Only the host's owner can open the name, and mounts it for others. Then all work as the host's owner through one mount, and no server can tell users apart.
3. A proof for each attach, as with `factotum`. That is what a network needs, and much for one machine.

The first is recommended. The server's own end stays with the server. A server over a network must ask for a proof, and `auth` is the place for it: `lib/fileserver` refuses it today, which 9P allows.

### 7.5 Servers

- `lib/fileserver` does the checks, once for all: walk, open, create, remove and wstat by the rules of `intro(5)` and `stat(5)`. The cases are in `permissions.md`. A tree gives the owner, the group, the mode and the directory of a file. The server has the list of groups and answers who is in one or leads it (done, `Groups` in `lib/fileserver`). The programs have the checks off until T7 and T8, as the kernel attaches everybody as `none` before T5.
- `diskfs` reads `/adm/users` when it starts, and at a mount when it has changed (done, T7). It uses only a list that nobody but `adm` and the root's owner can change now, by the owners, the modes and who changed it last. That proves nothing for the time before (decision 88). Without the file each user leads their own group, as `ramfs` does, but where others could have removed it nobody leads one.
- `diskfs -a` checks nothing, to mend a file system, and only the host's owner can start it, as the disk is theirs.
- `ramfs` keeps the owner, the group and the last writer of each file, and checks permissions (done, T8). Its root is its owner's, 755.
- `wsys` and `acme`: the files belong to the user who started the server. Others are refused at the attach, so one user can't take the windows, or the segments of the windows, of another. `wsys` sends the notes of a window only to the group of a process that has a file of that window open, whoever it belongs to (done, T8, decision 102). A program that became another user in a window keeps the mount, and with it what the owner can do there, until T9 gives `none` and `login` a new name space.

### 7.6 The start, and a login

**`init`**
- It runs as the host's owner. A file on the card, `/adm/owner`, names them. Then it writes `/dev/hostowner` and mounts the disk again, under the new name.
- **Without any disk** the owner is `r9` and nobody is asked, so the automatic runs go on. That means that the machine has none. A disk that is there and can't be mounted, a second one with an `/adm/owner` of its own, or a file that is missing
  or can't be read is a fault: `init` says so and asks at the console what to do, but opens no shell as the owner by itself.
- The shell runs as the host's owner, as on a terminal of Plan 9. It starts without a password only if the card says so, by the word `nologin` after the name in `/adm/owner`. Else `init` runs `login`.
- It posts the disk as `/srv/disk`, for mounts only and open to all, before there is any other user, and never removes it. Without a disk it takes the name all the same. Otherwise somebody could put a server there that the next login takes its home from.
- When a login ends, it ends every process that isn't the host's owner's, before it asks again: one that is left could read the next password from the console.
- `halt` as the status of a shell counts only from the owner's.

**`login name`**
- It asks for the password. An unknown name takes as long as a known one, and a wrong try is followed by a pause. `^C` starts it again and does nothing else.
- Then, in this order: a clean environment and directory, all closed but the console, a new name space, the user, the name space by `/lib/namespace`, the disk mounted as the new user, the shell in their home.
- r9 has no key that proves that a prompt is real. The page says so.

**`none name...`** runs a program as `none`: for what one doesn't trust. It does all that `login` does but the password and the home, and keeps descriptors 0 to 2. Without that the program would have the owner's files through the owner's mounts.

**The rest**
- `/lib/namespace` comes from the boot archive first. It gives each user a `/tmp` of their own, as who may write a directory may remove what others have there.
- `$path` becomes `/bin .`. Today `.` is first, so an `ls` in somebody's directory runs in place of the real one (tried).
- `/adm` is 755 and `adm`'s; `owner` and `users` are 644, `keys` 600. `login` refuses if others can read `keys` or write any of them.
- `/adm/keys` has the hashes: Argon2id, 19 MiB and 2 passes to start with, the parameters beside each hash, the time measured on a Pi 4 (section 5). A line that is empty or damaged lets nobody in. The card comes without any password.
- `passwd` is for the host's owner, who sets anybody's. For users to change their own it takes a server, as there is no setuid; that can come with `factotum`.

### 7.7 Cards that exist

Their files are `none`'s, and the home is `/usr/none`. Once `none` is nobody, these files belong to nobody, and the user can't write their own. So `diskfs` gets an option that gives all files of one user to another, and `cardcheck` or `init` says when a card needs it. It is run once, by hand, after a copy. It takes several names, as `r9` may own some by then.

### 7.8 What this doesn't do

- Whoever holds the card reads it. Nothing is encrypted.
- The user at the board is the host's owner, so on a machine with one user nothing protects the devices from that user's own programs. `none` does.
- A full table, all memory or all CPUs taken by one user still hurts the others, but for the few places that are kept.
- A user can hold an exclusive file open for good.

## 8. Subtasks

| # | What | Depends on |
|---|---|---|
| T1 | Names; a user in `Proc`; `/dev/user`, `/dev/hostowner`; `ps` shows it | |
| T2 | The table of all devices' files, then the check of owner and mode at open, create and remove | T1 |
| T3 | `/proc`: owner, `mem` of the moment of the open, the others after a change of user, notes and groups (S-17) | T2 |
| T4 | `/srv` and `#g`: owner, mode, one post for a Chan, posts for mounts only, by all our servers (S-16) | T2 |
| T5 | The mount device sends the user | T1, T4 |
| T6 | `lib/fileserver`: the checks, by the cases of `permissions.md` | |
| T7 | `diskfs`: `/adm/users`, `-a`, files from one user to another; the owner no longer changed by a wstat | T6 |
| T8 | `ramfs`, `wsys`, `acme`. A window's `consctl` takes any pid, and `wsys` sends its `interrupt` and `hangup` there as the host's owner: it must take only processes that use the window (decision 102). The segments have a bound: 24 windows, 64 MB for a picture, 64 segments in all | T5, T6 |
| T9 | `login`, `none`, `passwd`, `newuser`, `/lib/namespace`; `chgrp`. On a card that is there, **one step with the disk not served**, as a run of `diskfs` that ends, so that nobody can act in between: all files to `r9`, with `r9` as who changed them last; no directory writable by group or others; an `/adm` that is there under another name; and a new `/adm` with the owner and modes of 7.6, its text from the program and not from the card. (This step is there: `diskfs -o` says what it would do, `-O` does it, and `cargo xtask give` is the same on the host, decision 101. It also closes the files, not only the directories.) No owner on a card from before counts, as anybody could set them. Without a flag of its own it only says what it would do, to how many files, and under which name the old `/adm` stays. It refuses a disk that is being served. A cut in the middle does no harm: the new `/adm` comes last, and running it again ends the work; tested with a cut after each write, as `-r` is. The user reads this step in `what-users-may-not.md` before T9 is merged. The host's owner and the root's owner are the same user. Tests: each way of the three reviews of T7, and that another user is refused there (decision 88). The tools replace the list whole. The group of a file that is replaced (S-108). When `init` names another host's owner, `/tmp` has to be made again or given to them, as its files are the old one's **Not merged before S-109:** with a second login, a user who makes names in a loop could keep `wsys` from starting (mended, decision 100) | T5, T7, S-109 |
| T10 | `init`: the host's owner, `/adm`, `/srv/disk`, the end of a login; the card's files; the board's card. The home on a card from before is `/usr/none`: it becomes `/usr/r9` in the step of T9, or `init` finds it. An `/adm` that is there doesn't show that the step was done (decision 101): `init` may refuse what is wrong with the owners and modes of the root and `/adm`, and can't conclude more. **A start on an old card always gives a shell:** where the step wasn't done, or the root and `/adm` aren't right, `init` serves the disk as before, says what is wrong and which command to run, and starts the shell as the host's owner. That goes against 7.6, which gives no shell of the owner's when `/adm` is at fault: the user decides. How a new r9 gets onto a card without the loss of its files is for the user to decide first | T9 |
| T11 | Pages, a review of the whole as an attacker, the board | all |

T6 can start at once, beside T1. Until T10 every process is the host's owner's and `diskfs` starts with `-a`, so that each step can be merged and nothing is worse than today.

Tests: a selftest runs as `none` and as a second user, and tries each file of each device, another's process, another's name in `/srv`, and each request to each server. What is to be refused is written down first, from this sheet.

## 9. Decisions for the user

**Decided on 2026-12-30: all as recommended** (decision 84). The user is called `r9`. For 8 that is `argon2` 0.6.0, pinned.

1. **A user is a name, one for each process, and there is no setuid.** Recommended; it is Plan 9's. The other way is numbers with a table, as in Linux and QNX.
2. **The person at the machine is the host's owner**, who has all devices, as on a terminal of Plan 9. Recommended for a machine with one person. The other way is an owner apart, `adm`, and a shell with
   fewer rights: safer against one's own programs, and each use of a disk or of USB needs a step more.
3. **The host's owner may become any user by a write to `/dev/user`**, and `cap(3)` comes with the network. Recommended. The other way is `cap(3)` now: closer to Plan 9, and nobody would use it yet.
4. **Posts for mounts only**, so that servers can believe the name (7.4). Recommended. Plan 9 has no such bit. The other way is a proof at each attach, with a `factotum`, now.
5. **What is your user called, and is there a password?** Recommended: a name of your choice, `nologin` on your card for now, and passwords in M20 for whoever wants them, set by the host's owner. Passwords could also wait for M22.
6. **One's own processes may read each other's memory**, as in Plan 9 and classic Unix. Recommended: `db` attaches to what runs, and a program with keys can close itself with `private`. The other way is only the parent or a debugger that was named.
7. **The cards that exist are changed once by hand**, from `none` to your user, after a copy (7.7). Recommended. The other way is to write them anew.
8. **Argon2id: the crate `argon2`, or our own?** Recommended: the crate, in `login` and `passwd` only. It would be the first code from crates.io in a program that r9 carries. Written by ourselves it would be tested against the RFC's vectors.

## 10. Not verified

- What modes the files of `/proc` have by default in Plan 9 was not looked up.
- What was read as an attacker is the sheet before its last change. The change itself nobody has reviewed.
- What the checks cost at each walk and open. To be measured in T2 and T6.
- QNX: whether the ids a server gets are those of the connect or of the moment it asks. The pages don't say. Also whether reads and writes are checked against the open mode by its library.
- QNX: the policy's rules for changing type were read only in part.
- Fuchsia: how a person logs in there. Not looked for.
- Redox: whether today's servers still get uid and gid with each request. The source is an older post; what its `sudo` server checks was not found.
- Android's Binder gives a server the caller's uid from the kernel: from memory, the page opened didn't say it.
- `SO_PEERPIDFD`: known only through the D-Bus specification.
- The date of the OWASP page, and the exact publication day of SP 800-63B-4. Of the latter only the first third was read.
- Time and memory of Argon2id on a Pi 4 or 5: not measured, no figure found.
- `docs.kernel.org` addresses: I read the files in the clone, not those pages.

## 11. Sources of sections 2 to 6

Read as text, in whole or in the relevant part:
- QNX 8.0: procmgr_ability, abilities, ConnectClientInfo, -Ext, -Able, creating abilities, ability inheritance, ability domains, iofunc_check_access, iofunc_open, iofunc_client_info_able, MsgInfo, security policy language, implementing security policies, user ids for services, /etc/passwd, /etc/shadow, login, passwd
- Linux `Documentation/`: security/credentials, userspace-api/no_new_privs, userspace-api/landlock (parts), admin-guide/LSM/Yama, filesystems/9p, filesystems/fuse/fuse (parts)
- man7.org: access(2), setfsuid(2), execve(2), openat2(2), pidfd_open(2), socket(7), path_resolution(7), proc_pid_mem(5), shadow(5), agetty(8), pam(8)
- OpenBSD: pledge(2), unveil(2), doas.conf(5), crypt_checkpass(3), ttys(5), login_passwd(8), authenticate(3), getpeereid(3)
- FreeBSD: cap_enter(2), rights(4). Plan 9: attach(5), open(5)
- Papers and manuals: Capsicum (2010), Setuid Demystified (2002), The Confused Deputy (1988), seL4 white paper and reference manual, in parts
- RFC 9106, 5531 and 2623, in parts; D-Bus specification, one section; UK regulations 2023/1007, schedule 1
- Fuchsia: secure, rights, component capabilities. Genode Foundations 24.05: capability-based security. Redox: schemes, security, kernel-11, nsmgr and CWD, news of August 2026 (parts). Android: app sandbox, app security
- s6: local services, s6-sudod. systemd 257: run0. LWN 476947. oss-security 2012-01-18. CNX Software 2022-04-08. docs.rs argon2 0.6.0
- CVE records: 2012-0056, 2013-1959, 2013-4288, 2014-8989, 2016-9602, 2018-18955, 2019-6133, 2021-4034, 2023-0386

Read through a tool that answers questions about a page, so less exact:
- man7.org unix(7), ptrace(2), user_namespaces(7), capabilities(7), credentials(7); Fuchsia handles and dotdot; OWASP password storage; NIST SP 800-63B-4

Refused or empty: raspberrypi.com, wiki.qemu.org, nvd.nist.gov.
