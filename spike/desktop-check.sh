#!/bin/sh
# Boot the aarch64 kernel on QEMU's virt machine, start the window system with two windows
# that show nothing and read their keyboard, and use them with the machine's USB mouse and
# keyboard, by QEMU's monitor.
# usage: desktop-check.sh
# Passes when the keys go to the window that was made last, a click in the other raises it and
# makes it the current one, which a screenshot shows, the keys go there then, scripts that a press
# of another button starts make a window that is swept out and hide one that is picked, a
# border moves its window, a shell in a window does what is typed there, which it shows, ^C ends the
# shell's command and not the shell, what is typed before a ^C and not read is dropped, the
# label of the window is the name of the program that the shell waits for and then its own again
# or the one that the program set, a window moves while a program prints without end in
# another, the text is there again after a program has drawn, `window` says at the machine's
# shell that there is no such command, and the console has the keyboard again when the window
# system has ended.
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
limit=${BOOT_TIMEOUT:-240}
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

# Press the keys that type $1, with $pause seconds after each.
pause=0.05
type_text() {
    for key in $(echo "$1" | sed 's/./& /g; s/   / spc /g; s/^  / spc /; s|/|slash|g; s/>/shift-dot/g'); do
        echo "sendkey $key 20" >&3
        sleep $pause
    done
}

has_said() { grep -qaF "$1" "$dir/log"; }

# See whether the line "echo stray >/tmp/stray" is above the cursor, a block at the start of its
# row: the bar of the first e, and the tail of the last y, where it is if no key was lost.
has_stray() {
    for y in $(seq 81 20 341); do
        has_pixels 561,$y,$white 569,$y,$white 571,$y,$black \
            561,$((y - 10)),$white 777,$((y - 5)),$white && return
    done
    return 1
}

# Wait until the label of the window $1 is $2.
expect_label() {
    labels=$((labels + 1))
    shell "while(! ~ \`{cat /mnt/$1/label} $2) sleep 1; echo label $labels^' is right'" \
        "label $labels is right"
}
labels=0

# See whether the command given succeeds soon.  On a busy machine it may yet do so later.
is_soon() {
    for _ in $(seq 100); do
        "$@" 2>/dev/null && return
        sleep 0.1
    done
    return 1
}

# Type the line $1 in the window, and again until the rest, a command, succeeds, as QEMU's
# keyboard loses keys that a busy machine is slow to take.  It is typed slower then, and what
# the last line started is ended first, with the key $again.
enter() {
    line=$1; shift
    tries=0 pause=0.05
    try_line() {
        if [ $tries -gt 0 ]; then
            echo "desktop-check: \"$line\" is typed again"
            pause=0.3
            [ -n "$again" ] && echo "sendkey $again 20" >&3 && sleep 1
        fi
        tries=$((tries + 1))
        echo "sendkey ctrl-u 20" >&3
        sleep $pause
        type_text "$line"
        echo "sendkey ret 20" >&3
        is_soon "$@"
    }
    wait_for "\"$line\" does nothing in the window" try_line "$@"
}
again=ctrl-c

# Have the machine's shell say "$1 came" once its command $2 succeeds.
watch_for() {
    echo "while(! $2 >/dev/null >[2]/dev/null) sleep 1; echo $1^' came'" >&4
}

# Type the line $1 in the window until the file $2 has the text $3.
enter_for_file() {
    watch_for "$2" "~ \`{cat $2 >[2]/dev/null} $3"
    enter "$1" has_said "$2 came"
}

# Press ^C until no process has the argument $1.  Another process than the one that carries
# the keys sends the note, so what is typed next could else be read by the last command.
interrupt() {
    echo "while(grep $1 /proc/*/args >/dev/null >[2]/dev/null) sleep 1; echo $2^' has ended'" >&4
    try_interrupt() { echo "sendkey ctrl-c 20" >&3; is_soon has_said "$1 has ended"; }
    wait_for "^C does not end $2" try_interrupt "$2"
}

background=304050 line=e04040 frame=707880 current=4080d0 black=000000 white=ffffff
wait_for "no shell was started" grep -qF 'init: starting rc' "$dir/log"
# The scripts for the other buttons go here, once a press has found none.
shell "mkdir /tmp/bin && bind -b /tmp/bin /bin && echo scripts^' can come'" "scripts can come"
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
at_x=512 at_y=384 right=2 middle=4
# Move the mouse to $1, $2.
go() {
    echo "mouse_move $(($1 - at_x)) $(($2 - at_y))" >&3
    at_x=$1 at_y=$2
}
# Press and let go of the button $1. The monitor numbers them as QEMU does, not as r9 does.
click() { echo "mouse_button $1" >&3; echo "mouse_button 0" >&3; }
# Press the right button at the place $1, $2 or the next pixel, and wait until the pixels after
# those say so.  The machine may get a press together with the move that follows it, so the next
# move must wait for that.
press() {
    go "$1" "$2"
    echo "mouse_button $right" >&3
    go $(($1 + 1)) $(($2 + 1))
    shift 2
    wait_for "no press" has_pixels "$@"
}
go 150 150
wait_for "no cursor where the mouse is" has_pixels 150,150,$black 151,151,$white
click 1
shell "while(! ~ \`{cat /mnt/1/wctl} current) sleep 1; echo one^' was clicked'" "one was clicked"
wait_for "the first window is not on top" has_pixels 400,85,$current 400,185,$black 600,185,$frame

has_key() { echo "sendkey q 40" >&3; sleep 0.5; echo "cat /tmp/one" >&4; grep -qaF cq "$dir/log"; }
wait_for "the first window gets no key" has_key
shell "if(! grep cq /tmp/two >/dev/null) echo two^' has none'" "two has none"

# Click in the window $1 until it is the current one, and print the word $2 then:
# a script that does not come may have the first click dropped.
is_current() {
    click 1; sleep 0.5
    echo "if(~ \`{cat /mnt/$1/wctl} current) echo $2^' is it'" >&4
    grep -qaF "$2 is it" "$dir/log"
}
go 800 600; click $right
go 600 450
wait_for "the mouse is lost without a script" is_current 2 missing

put() { echo "echo '$2' >>/tmp/bin/$1" >&4; }
put winmenu '#!/bin/rc'
put winmenu 'window -m -r 0 0 40 40 cat /dev/mouse >/tmp/told >[2]/dev/null'
put winmenu 'mount /srv/wsys /mnt'
put winmenu 'if(~ $#* 0) exec window -r `{cat /mnt/sweep} -l swept cat /dev/kbd'
put winmenu 'if(~ $1 1) echo hide >/mnt/`{cat /mnt/pick}/wctl'
put textmenu '#!/bin/rc'
put textmenu 'echo died >/tmp/died'
put textmenu 'exit dies'
shell "echo scripts^' are there'" "scripts are there"

# The menu is a window with a program that never ends, and a click beside it closes it.
go 800 600; click $right
wait_for "no window for a menu" has_pixels 781,581,$black 819,619,$black 779,581,$background
go 900 300; click 1
wait_for "the script does not ask for a place" has_pixels 900,300,$white 895,300,$white \
    781,581,$background
press 900 300 901,301,$white 896,301,$white
go 950 400
wait_for "no outline" has_pixels 901,350,$line 930,301,$line 930,350,$background
echo "mouse_button 0" >&3
wait_for "no window where it was swept" has_pixels 915,310,$black 899,310,$current 930,275,$current

# Click in the first window and leave it at once, and see whether the menu is told of the press.
# That is kept for a while only, so on a slow machine it takes more than one.  The script before
# must be over first: a click closes its menu, which is around the mouse when the script is late, so
# one of two is beside it, and another ends its question.
tries=0
is_kept() {
    tries=$((tries + 1))
    go 950 500; click 1; sleep 0.5
    go 950 600; click 1; sleep 0.5
    echo "rm -f /tmp/told; ps | grep winmenu >/dev/null || echo try^' $tries can begin'" >&4
    sleep 0.5
    grep -qaF "try $tries can begin" "$dir/log" || return 1
    go 150 150; click $right
    go 850 650
    for _ in 1 2 3 4 5 6; do
        sleep 0.5
        echo "grep ' 4 ' /tmp/told >/dev/null >[2]/dev/null && echo press^' $tries was kept'" >&4
        grep -qaF "press $tries was kept" "$dir/log" && return 0
    done
    return 1
}
wait_for "the menu gets no press" is_kept
click 1
wait_for "the script does not ask for a window" has_pixels 850,650,$white 845,650,$white
go 600 450; click $right
shell "while(! ~ \`{cat /mnt/hidden} two) sleep 1; echo two^' is hidden'" "two is hidden"
wait_for "a hidden window is shown" has_pixels 650,450,$background

press 300 85 301,86,$black 302,87,$white
go 320 105
echo "mouse_button 0" >&3
shell "while(~ \`{cat /mnt/1/wctl} 100) sleep 1; echo one^' was moved'" "one was moved"
wait_for "a border does not move the window" has_pixels 116,300,$background 118,300,$frame

go 850 650; click $middle
shell "while(! test -s /tmp/died) sleep 1; echo menu^' has died'" "menu has died"
go 200 200
wait_for "the mouse is lost with a script that dies" is_current 1 dead

# The shell's prompt is two columns, and then comes what is typed.  Its cursor is a block.
place="560 60 440 300"
shell "window -r $place -l shell &; while(! grep '^560 60 .*current' /mnt/*/wctl >/dev/null >[2]/dev/null) sleep 1; echo shell^' is there'" \
    "shell is there"
shell "for(w in /mnt/[0-9]*) if(grep '^560 60 ' \$w/wctl >/dev/null >[2]/dev/null) echo the^' shell has' \$w" \
    "the shell has /mnt/"
number=$(tr -d '\r' <"$dir/log" | sed -n 's|.*the shell has /mnt/\([0-9]*\)$|\1|p')
wait_for "the shell shows no prompt" has_pixels 581,61,$white 591,61,$black
# The stem of the d, and the cursor after it.
shows_text() {
    echo "sendkey ctrl-u 20" >&3
    sleep 0.05
    type_text pwd
    is_soon has_pixels 607,64,$white 611,61,$white 621,61,$black
}
wait_for "what is typed is not shown" shows_text
enter_for_file "pwd >/tmp/typed" /tmp/typed '$home'

watch_for "cat of the console" "grep /dev/cons /proc/*/args"
enter "cat /dev/cons >/tmp/kept" has_said "cat of the console came"
again=
enter_for_file "to cat" /tmp/kept to
again=ctrl-c
interrupt /dev/cons "cat of the console"
enter_for_file "echo alive >/tmp/alive" /tmp/alive alive

expect_label $number shell
watch_for "cat without end" "grep zero /proc/*/args"
enter "cat /dev/zero" has_said "cat without end came"
expect_label $number cat
shell "echo move 20 400 >/mnt/1/wctl; echo move^' is done'" "move is done"
wait_for "no window moves beside a program without end" has_pixels 200,385,$frame 200,105,$background
shell "if(grep zero /proc/*/args >/dev/null >[2]/dev/null) echo cat^' runs yet'" "cat runs yet"
# Nobody reads the line.  A line that is typed again leaves the one before, so `cat` goes on.
again=
enter "echo stray >/tmp/stray" has_stray
again=ctrl-c
interrupt zero "cat without end"
enter_for_file "echo clean >/tmp/clean" /tmp/clean clean
shell "if(! cat /tmp/stray >/dev/null >[2]/dev/null) echo nothing^' strayed'" "nothing strayed"
expect_label $number shell
enter_for_file "echo mine >/dev/label" /mnt/$number/label mine
enter_for_file "cat /dev/label >/tmp/label" /tmp/label cat
expect_label $number mine

enter "fbflip 100000" has_pixels 980,300,404040
interrupt 100000 "the program that draws"
# The prompt and the cursor, in the row where the text ends.
has_prompt() {
    for y in $(seq 61 20 341); do
        has_pixels 581,$y,$white 591,$y,$black 980,300,$black && return
    done
    return 1
}
wait_for "the text is not there again" has_prompt
enter_for_file "echo again >/tmp/again" /tmp/again again
shell "window nosuch" "window: nosuch: "
shell "kill wsys | rc; while(ps | grep wsys >/dev/null) sleep 1; echo wsys^' is gone'" "wsys is gone"
types() {
    for key in f r minus e e; do echo "sendkey $key 40" >&3; sleep 0.1; done
    grep -qF "fr-ee" "$dir/log"
}
wait_for "the console has no keyboard" types
grep -qi panic "$dir/log" && fail "panic"
echo "desktop-check: ok"
