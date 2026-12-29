#!/bin/sh
# Boot the aarch64 kernel on QEMU's virt machine, start the window system with two windows
# that show nothing and read their keyboard, and use them with the machine's USB mouse and
# keyboard, by QEMU's monitor.
# usage: desktop-check.sh
# Passes when the keys go to the window that was made last, a click in the other raises it and
# makes it the current one, which a screenshot shows, the keys go there then, a shell in a
# window does what is typed there, which it shows, ^C ends the shell's command and not the
# shell, a window moves while a program prints without end in another, the text is there again
# after a program has drawn, and the console has the keyboard again when the window system has
# ended.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
dir=$(mktemp -d)
pid=
reader=
# End QEMU and take the directory away, however the script ends.
clean_up() {
    [ -n "$pid" ] && kill "$pid" 2>/dev/null && wait "$pid" 2>/dev/null
    [ -n "$reader" ] && kill "$reader" 2>/dev/null && wait "$reader" 2>/dev/null
    rm -rf "$dir"
}
trap clean_up EXIT
trap 'exit 1' HUP INT TERM
limit=${BOOT_TIMEOUT:-90}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt) || exit 1
set -- $args

mkfifo "$dir/monitor.in" "$dir/monitor.out" "$dir/keys"
# Opened both ways, so that nobody waits for QEMU to open its end.
exec 3<>"$dir/monitor.in" 4<>"$dir/keys" 5<>"$dir/monitor.out"
# The monitor stops when nobody reads what it says.
cat <&5 >/dev/null &
reader=$!
qemu-system-aarch64 "$@" -display none -monitor "pipe:$dir/monitor" -kernel "$kernel" \
    <"$dir/keys" >"$dir/log" 2>&1 &
pid=$!
end=$(($(date +%s) + limit))

fail() {
    echo "desktop-check: $1"
    echo "---- console ----"; cat -v "$dir/log"
    [ -n "${KEEP_SHOT:-}" ] && cp "$dir/shot.ppm" "$KEEP_SHOT"
    exit 1
}

# Wait until the command given succeeds, and fail with the text $1 when QEMU ends or the time
# for the whole check is up.
wait_for() {
    what=$1; shift
    while ! "$@" 2>/dev/null; do
        kill -0 "$pid" 2>/dev/null || fail "QEMU ended early: $what"
        [ "$(date +%s)" -ge "$end" ] && fail "$what"
        sleep 0.1
    done
}

# Type the line $1 at the shell, and wait for the text $2, which the line must not hold.
shell() {
    echo "$1" >&4
    wait_for "no \"$2\"" grep -qaF "$2" "$dir/log"
}

# Take a screenshot, and see whether each argument, as x,y,rrggbb, is a pixel of it.
has_pixels() {
    rm -f "$dir/shot.ppm"
    echo "screendump $dir/shot.ppm" >&3
    header=$(printf 'P6\n1024 768\n255\n' | wc -c)
    size=$((header + 1024 * 768 * 3))
    until [ "$(wc -c <"$dir/shot.ppm")" -eq $size ]; do
        [ "$(date +%s)" -ge "$end" ] && return 1
        sleep 0.05
    done
    for wanted; do
        x=${wanted%%,*} y=${wanted#*,}
        y=${y%,*}
        at=$((header + (y * 1024 + x) * 3))
        got=$(od -An -v -tx1 -j $at -N 3 "$dir/shot.ppm" | tr -d ' \n')
        [ "$got" = "${wanted##*,}" ] || return 1
    done
}

# Press the keys that type the line $1, and Enter.
type_line() {
    for key in $(echo "$1" | sed 's/./& /g; s/   / spc /g; s/^  / spc /; s|/|slash|g; s/>/shift-dot/g; s/;/semicolon/g'); do
        echo "sendkey $key 20" >&3
        sleep 0.05
    done
    echo "sendkey ret 20" >&3
}

# Wait until the file $1 has the text $2, which something in a window writes.
has_file() {
    shell "while(! ~ \`{cat $1 >[2]/dev/null} $2) sleep 1; echo $3^' came'" "$3 came"
}

# Press ^C, and wait until no process has the argument $1.  Another process than the one that
# carries the keys sends the note, so what is typed next could else be read by the last command.
interrupt() {
    echo "sendkey ctrl-c 20" >&3
    shell "while(grep $1 /proc/*/args >/dev/null >[2]/dev/null) sleep 1; echo $2^' has ended'" \
        "$2 has ended"
}

frame=707880 current=4080d0 black=000000 white=ffffff
wait_for "no shell was started" grep -qF 'init: starting rc' "$dir/log"
shell "wsys && mount /srv/wsys /mnt && echo windows^' can come'" "windows can come"
for name in one two; do
    case $name in
    one) id=1 place="100 100 400 300" ;;
    two) id=2 place="300 200 400 300" ;;
    esac
    echo "window -r $place -l $name cat /dev/kbd >/tmp/$name &" >&4
    shell "while(! ~ \`{cat /mnt/$id/wctl >[2]/dev/null} current) sleep 1; echo $name^' is there'" \
        "$name is there"
done
# The title of the second is over the first's picture.
wait_for "the second window is not on top" has_pixels 400,85,$frame 400,185,$current

# `cat` may not have opened its keyboard yet, and then a key is for nobody.
reads() { echo "sendkey b 40" >&3; sleep 0.5; echo "cat /tmp/two" >&4; grep -qaF cb "$dir/log"; }
wait_for "the second window gets no key" reads

# The mouse starts in the middle of the screen.
wait_for "no cursor before the mouse moves" has_pixels 512,384,$black 513,385,$white
echo "mouse_move -362 -234" >&3
wait_for "no cursor where the mouse is" has_pixels 150,150,$black 151,151,$white
echo "mouse_button 1" >&3
echo "mouse_button 0" >&3
shell "while(! ~ \`{cat /mnt/1/wctl} current) sleep 1; echo one^' was clicked'" "one was clicked"
wait_for "the first window is not on top" has_pixels 400,85,$current 400,185,$black 600,185,$frame

has_key() { echo "sendkey q 40" >&3; sleep 0.5; echo "cat /tmp/one" >&4; grep -qaF cq "$dir/log"; }
wait_for "the first window gets no key" has_key
shell "if(! grep cq /tmp/two >/dev/null) echo two^' has none'" "two has none"

# The shell's prompt is two columns, and then comes what is typed.  Its cursor is a block.
place="560 60 440 300"
shell "window -r $place -l shell &; while(! ~ \`{cat /mnt/3/wctl >[2]/dev/null} current) sleep 1; echo shell^' is there'" \
    "shell is there"
wait_for "the shell shows no prompt" has_pixels 581,61,$white 591,61,$black
type_line "pwd >/tmp/typed"
has_file /tmp/typed '$home' "the home"
# The stem of the d, and the cursor in the next row.
wait_for "what is typed is not shown" has_pixels 607,64,$white 581,81,$white 591,81,$black

type_line "cat /dev/cons >/tmp/kept"
type_line "to cat"
has_file /tmp/kept to "a line for cat"
interrupt /dev/cons "cat of the console"
type_line "echo alive >/tmp/alive"
has_file /tmp/alive alive "a line for the shell"

type_line "echo endless >/tmp/endless ; cat /dev/zero"
has_file /tmp/endless endless "the program without end"
shell "echo move 20 400 >/mnt/1/wctl; echo move^' is done'" "move is done"
wait_for "no window moves beside a program without end" has_pixels 200,385,$frame 200,85,304050
shell "if(grep zero /proc/*/args >/dev/null >[2]/dev/null) echo cat^' runs yet'" "cat runs yet"
interrupt zero "cat without end"

type_line "fbflip 100000"
wait_for "no program draws in the shell's window" has_pixels 980,300,404040
interrupt 100000 "the program that draws"
wait_for "the text is not there again" has_pixels 607,64,$white 980,300,$black
type_line "echo again >/tmp/again"
has_file /tmp/again again "the shell again"
shell "kill wsys | rc; while(ps | grep wsys >/dev/null) sleep 1; echo wsys^' is gone'" "wsys is gone"
types() {
    for key in f r minus e e; do echo "sendkey $key 40" >&3; sleep 0.1; done
    grep -qF "fr-ee" "$dir/log"
}
wait_for "the console has no keyboard" types
grep -qi panic "$dir/log" && fail "panic"
echo "desktop-check: ok"
