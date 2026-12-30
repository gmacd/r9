#!/bin/sh
# Halt the aarch64 kernel on QEMU's virt machine, with a disk and with windows, while programs
# there have something to do or hang.
# usage: halt-check.sh [case ...]
# saves: acme's text that isn't saved is on the disk after a halt, and so is what a program writes
#   that needs longer for its hangup than the console takes to say so.
# again: one that hangs is waited for, a window says so, and a halt typed there ends the wait.
# serial: so does one at the serial console, where the first shell had halted the machine.
# window: a halt in a window keeps that window until its shell has done its sigexit, and one at the
#   first shell, which is still there, ends the wait for another window.
# alone: when nobody types anything the machine halts all the same.
# stopped: also when the window system does nothing any more.
# full: with no room on the disk acme says that its text is in memory only.
# With KEEP_SHOT the last screenshot is kept in that file when a case fails, and with KEEP_WINDOW the
# one with the window of `again`.  Without a case all are done.  The times in the machine aren't looked at.
set -u
cd "$(dirname "$0")/.." || exit 1
. spike/room.sh
dir=$(mktemp -d)
pid=
reader=
clean_up() {
    [ -n "$pid" ] && kill "$pid" 2>/dev/null && wait "$pid" 2>/dev/null
    [ -n "$reader" ] && kill "$reader" 2>/dev/null && wait "$reader" 2>/dev/null
    rm -rf "$dir"
}
trap clean_up EXIT
trap 'exit 1' HUP INT TERM
limit=${BOOT_TIMEOUT:-120}
halted="init: all memory was given back"
cargo xtask mkfs "$dir/disk" 32M >/dev/null 2>&1 || { echo "halt-check: no image"; exit 1; }
args=$(cargo xtask qemu-args --arch aarch64 --machine virt --no-windows --disk "$dir/disk") || exit 1
mkfifo "$dir/monitor.in" "$dir/monitor.out" "$dir/keys"
exec 3<>"$dir/monitor.in" 4<>"$dir/keys" 5<>"$dir/monitor.out"
cat <&5 >/dev/null &
reader=$!

fail() {
    echo "halt-check: $part: $1"
    echo "---- console ----"
    cat -v "$dir/log"
    [ -n "${KEEP_SHOT:-}" ] && cp "$dir/shot.ppm" "$KEEP_SHOT"
    exit 1
}

wait_for() {
    what=$1
    shift
    while ! "$@" 2>/dev/null; do
        kill -0 "$pid" 2>/dev/null || fail "QEMU ended early: $what"
        [ "$(date +%s)" -ge "$end" ] && fail "$what"
        sleep 0.05
    done
}

says() { grep -qaF "$1" "$dir/log"; }

# Type the line $1 at the shell, and wait for the text $2, which the line must not hold.
shell() {
    echo "$1" >&4
    wait_for "no \"$2\"" says "$2"
}

# Take a screenshot, and see whether the pixel at $1, $2 is $3.
has_pixel() {
    rm -f "$dir/shot.ppm"
    echo "screendump $dir/shot.ppm" >&3
    header=$(printf 'P6\n1024 768\n255\n' | wc -c)
    until [ "$(wc -c <"$dir/shot.ppm")" -eq $((header + 1024 * 768 * 3)) ]; do
        [ "$(date +%s)" -ge "$end" ] && return 1
        sleep 0.05
    done
    at=$((header + ($2 * 1024 + $1) * 3))
    [ "$(od -An -v -tx1 -j $at -N 3 "$dir/shot.ppm" | tr -d ' \n')" = "$3" ]
}
lacks_pixel() { ! has_pixel "$@" && [ -s "$dir/shot.ppm" ]; }

keys() {
    for key; do
        echo "sendkey $key 20" >&3
        sleep 0.05
    done
}

# Boot, start the window system, and see its background.
background=304050
boot() {
    end=$(($(date +%s) + limit))
    : >"$dir/log"
    # shellcheck disable=SC2086
    qemu-system-aarch64 $args -display none -monitor "pipe:$dir/monitor" \
        -kernel target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz <"$dir/keys" >"$dir/log" 2>&1 &
    pid=$!
    wait_for "no shell was started" says "init: starting rc"
    shell "wsys && mount /srv/wsys /mnt && echo windows^' can come'" "windows can come"
    wait_for "no window system" has_pixel 1000 740 $background
}

# Wait for the end, and see that the disk is in order.
ends() {
    wait_for "the machine isn't halted" says "$halted"
    grep -qai panic "$dir/log" && fail "panic"
    says "did not end" && fail "the disk's server was killed"
    kill "$pid"
    wait "$pid" 2>/dev/null
    pid=
    cargo xtask fsck "$dir/disk" >/dev/null 2>&1 || fail "the disk is not in order"
}

# Have acme in a window with a text that isn't saved.
edit() {
    echo "window -r 10 30 1000 700 acme /tmp/new &" >&4
    wait_for "no window for acme" has_pixel 16 84 ffffff
    echo "mouse_move -312 -84" >&3
    wait_for "no mouse in the text" has_pixel 200 300 000000
    keys q r
    wait_for "typing changes nothing" has_pixel 16 84 101870
}

# Have a window whose program goes on after a hangup.
hang() {
    shell "window -r 100 100 300 200 rc -c 'fn sighup {echo hung^'' up'' >''#c/cons''}; echo it hangs >''#c/cons''; while() sleep 1000'" \
        "it hangs"
}
waits="init: waits up to"
again="init: told again, no longer waits for process"
gives_up="init: no longer waits for process"

saves() {
    boot
    edit
    shell "window -r 100 100 300 200 rc -c 'fn sighup {sleep 4; echo slow >\$home/slow; exit}; echo it runs >''#c/cons''; while() sleep 1000'" \
        "it runs"
    echo halt >&4
    ends
    says "acme: what isn't saved is in /n/disk/usr/none/acme.dump.1." || fail "acme saved nothing"
    says "no longer waits" && fail "a program that ends was cut off"
    boot
    shell "grep -l qr \$home/acme.dump.1.* && cat \$home/slow && echo both^' are there'" "both are there"
    echo halt >&4
    ends
}

again() {
    boot
    hang
    echo halt >&4
    wait_for "init doesn't say that it waits" says "$waits"
    wait_for "no window says it" has_pixel 215 250 ffffff
    [ -n "${KEEP_WINDOW:-}" ] && cp "$dir/shot.ppm" "$KEEP_WINDOW"
    keys h a l t ret
    ends
    says "$again" || fail "the keyboard doesn't end the wait"
    says "hung up" || fail "the program got no hangup"
}

serial() {
    boot
    hang
    echo halt >&4
    wait_for "init doesn't say that it waits" says "$waits"
    echo halt >&4
    ends
    says "$again" || fail "a second halt doesn't end the wait"
}

window() {
    boot
    hang
    echo "fn sigexit {for(i in 1 2 3) {echo bye^' of the window' \$i >'#c/cons'; ls / >/dev/null}}" >&4
    shell "window -r 560 60 400 300 -l last; while(! grep '^560 60 .*current' /mnt/*/wctl >/dev/null) sleep .1; echo it^' is current'" \
        "it is current"
    keys h a l t ret
    wait_for "init doesn't say that it waits" says "$waits"
    says "bye of the window 3" || fail "the shell in the window had no time for its sigexit"
    echo halt >&4
    ends
    says "$again" || fail "a halt at the first shell doesn't end the wait"
}

alone() {
    boot
    hang
    echo halt >&4
    ends
    says "$waits" || fail "init doesn't say that it waits"
    says "$gives_up" || fail "init doesn't say that it gives up"
}

stopped() {
    boot
    shell "for(p in \`{ps | awk '\$NF==\"wsys\" {print \$1}'}) echo stop >/proc/\$p/ctl & sleep 2; echo wsys^' is stopped'" \
        "wsys is stopped"
    echo halt >&4
    ends
    says "$waits" || fail "init doesn't say that it waits"
}

full() {
    boot
    edit
    shell "dd -if /dev/zero -of /n/disk/fill -bs 64k >[2]/dev/null; dd -if /dev/zero -of /n/disk/rest -bs 512 >[2]/dev/null; echo it^' is full'" \
        "it is full"
    echo halt >&4
    ends
    says "acme: what isn't saved is in /tmp/acme.dump." || fail "acme doesn't say where its text is"
    says "which a halt empties" || fail "acme doesn't say that its text is lost"
}

[ $# -gt 0 ] || set -- saves again serial window alone stopped full
for part; do $part; done
echo "halt-check: ok"
