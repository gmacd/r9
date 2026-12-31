#!/bin/sh
# Boot the aarch64 kernel on QEMU's virt machine, which starts into a window with a shell, and use
# that.  Then log in again with a `winstart` in the home, which makes two windows that show nothing
# and read their keyboard, and use those with the machine's USB mouse and keyboard, by QEMU's
# monitor.
# usage: desktop-check.sh
# Passes when the machine's own window runs what is typed there, a login while the windows are there
# leaves them alone, the next one after the window system was killed starts it again, the keys go to the window that was made last, a click in the other raises it and
# makes it the current one, which a screenshot shows, the keys go there then, scripts that a press
# of another button starts make a window that is swept out and hide one that is picked, a
# border moves its window, each entry of the menu on the right button does its part and leaves no
# process, an edge, a corner and two clicks on the title give a window another size, in which its
# text is wrapped anew and the programs that draw go on, a shell in a window does what is typed there, which it shows, ^C ends the
# shell's command and not the shell, also in a shell of `none`, what is typed before a ^C and not read is dropped, the
# label of the window is the name of the program that the shell waits for and then its own again
# or the one that the program set, a command that is selected in one window runs in another, by
# Paste and Enter and by Send, a second click near the lower edge of the screen sends nothing, a line
# that is too long to paste is refused, ^C ends a paste that waits, one of 140 KB is all there, the scroll bar goes to both ends, `text` has all the text of its
# window, a program puts the mouse at a place in its window, a window moves while a program prints without end in
# another, the text is there again after a program has drawn, `window` says at the machine's
# shell that there is no such command, New shows it when there are too many windows, the console has
# the keyboard again when the window system has ended, the next one has the mouse though a button was held, and `halt` in a window, beside others with
# programs that run, ends the machine with all memory given back.  It prints the parts of the time from a press to the menu, which can't fail.
# KEEP_SHOTS is a directory for a screenshot of each menu, if it is set.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. spike/room.sh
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
# This does far more than a boot.
limit=$((2 * ${BOOT_TIMEOUT:-240}))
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
        has_pixels 571,$y,$white 579,$y,$white 581,$y,$black \
            571,$((y - 10)),$white 787,$((y - 5)),$white && return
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

background=304050 outline=e04040 frame=707880 current=4080d0 black=000000 white=ffffff
wait_for "no shell was started" grep -qF 'init: starting rc' "$dir/log"
# Mount the windows on /mnt, once they are there, and print the word $1 then.
mount_windows() {
    shell "while(! mount /srv/wsys /mnt >[2]/dev/null) sleep 1; echo $1^' can come'" "$1 can come"
}
mount_windows windows
shell "while(! ~ \`{cat /mnt/1/wctl >[2]/dev/null} current) sleep 1; echo first^' is there'" \
    "first is there"
shell "cat /mnt/1/wctl" "40 60 900 600 visible current"
wait_for "no first window" has_pixels 39,300,$current 20,300,$background
enter_for_file "pwd >/tmp/first" /tmp/first '$home'
shell "wsys -i winstart && echo another^' start'" "another start"
has_said "wsys: " && fail "a window system that runs already is an error"
shell "if(! test -d /mnt/2) echo no^' second window'" "no second window"
shell "window -w -r 40 60 100 80 rc -c 'wsys -i winstart' >[2]/tmp/said; cat /tmp/said; if(! test -s /tmp/said) echo quiet^' in a window'" \
    "quiet in a window"

# Scripts for the other buttons go here, in place of those of the machine.
own=/tmp/bin/rc
shell "mkdir /tmp/bin && mkdir $own && echo scripts^' can come'" "scripts can come"
put() { echo "echo '$2' >>$own/$1 && chmod +x $own/$1" >&4; }
put winstart '#!/bin/rc'
put winstart 'window -r 100 100 400 300 -l one cat /dev/kbd >/tmp/one'
put winstart 'nosuch'
put winstart 'window -r 300 200 400 300 -l two cat /dev/kbd >/tmp/two'
put winstart 'while() sleep 1000'
shell "kill wsys | rc; while(ps | grep wsys >/dev/null) sleep 1; echo the^' first is gone'" \
    "the first is gone"
shell exit "init: rc ended"
mount_windows "own windows"
shell "while(! ~ \`{cat /mnt/2/wctl >[2]/dev/null} current) sleep 1; echo both^' are there'" \
    "both are there"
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
go 800 600; click $middle
go 600 450
wait_for "the mouse is lost without a script" is_current 2 missing

put winmenu '#!/bin/rc'
put winmenu 'window -mw -r 0 0 40 40 cat /dev/mouse >/tmp/told >[2]/dev/null'
put winmenu 'mount /srv/wsys /mnt'
put winmenu 'if(~ $#* 0) exec window -r `{cat /mnt/sweep} -l swept cat /dev/kbd'
put winmenu 'if(~ $1 1) echo hide >/mnt/`{cat /mnt/pick}/wctl'
put textmenu '#!/bin/rc'
put textmenu 'echo died >/tmp/died'
put textmenu 'exit dies'
shell "echo scripts^' are there'" "scripts are there"

# The menu is a window with a program that never ends and draws nothing, so it is not seen, and a
# click beside it closes it.
go 800 600; click $right
shell "while(! grep '^7[78][019] 5[78][019] 40 40 ' /mnt/*/wctl >/dev/null >[2]/dev/null) sleep 1; echo popup^' is there'" "popup is there"
wait_for "a menu that has drawn nothing is seen" has_pixels 781,581,$background 819,619,$background
go 900 300; click 1
wait_for "the script does not ask for a place" has_pixels 900,300,$white 895,300,$white
press 900 300 901,301,$white 896,301,$white
go 950 400
wait_for "no outline" has_pixels 901,350,$outline 930,301,$outline 930,350,$background
echo "mouse_button 0" >&3
wait_for "no window where it was swept" has_pixels 925,310,$black 899,310,$current 930,275,$current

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

go 300 300; click $middle
shell "while(! test -s /tmp/died) sleep 1; echo menu^' has died'" "menu has died"
go 200 200
wait_for "the mouse is lost with a script that dies" is_current 1 dead

# The menus, which the machine's own scripts make from here on.  The windows
# there are: 1, at 118 120, one that was swept, and 2, hidden.
shell "rm $own/winmenu $own/textmenu; echo own^' menu'" "own menu"
paper=e8ecf0 chosen=4080d0
# Say where a menu of $1 items is whose middle is at $2, $3.
place_menu() {
    items=$1 left=$(($2 - 60)) top=$(($3 - 15 * $1 - 2))
}
# See whether the menu is there with the item $1 under the mouse, counted from 1, or none for 0.
# The cursor goes 14 to the right and 13 down.
has_menu() {
    under=$1
    set --
    for item in $(seq $items); do
        colour=$paper
        [ $item = "$under" ] && colour=$chosen
        set -- "$@" $((left + 4)),$((top + 30 * item - 25)),$colour
        set -- "$@" $((left + 115)),$((top + 30 * item)),$colour
    done
    has_pixels "$@"
}
has_no_menu() { ! has_menu "$1" && ! has_menu 0; }
keep_shot() { [ -z "${KEEP_SHOTS:-}" ] || cp "$dir/shot.ppm" "$KEEP_SHOTS/$1.ppm"; }
# Move the mouse to the item $1 of the menu.
go_to_item() {
    go $((left + 90)) $((top + 30 * $1 - 20))
    wait_for "the item $1 is not under the mouse" has_menu "$1"
}
# Choose the item $1 of $2 with a press of $button at $3, $4, and call its screenshot $5.  The mouse is moved
# to the first one before, as a button that is held where the mouse lay chooses nothing.  Nor does
# one that is let go too early for the menu on a busy machine, and then a click must.
button=$right
choose() {
    go "$3" "$4"
    place_menu "$2" "$3" "$4"
    echo "mouse_button $button" >&3
    is_there() { has_menu 0 || has_menu $((items / 2)) || has_menu $((items / 2 + 1)); }
    wait_for "no menu of $2 items for $5" is_there
    [ "$1" = 1 ] || go_to_item 1
    go_to_item "$1"
    keep_shot "$5"
    sleep 0.5
    echo "mouse_button 0" >&3
    until is_soon has_no_menu "$1"; do
        [ "$(date +%s)" -ge "$end" ] && fail "the menu stays for $5"
        click 1
    done
}
# Wait until no process of a menu is there, and print the word $1 for the wait.
is_over() {
    echo "ps | grep -e '(menu|winmenu|textmenu)\$' >/dev/null || grep -e '/mnt/(sweep|pick|drag)' /proc/*/args >/dev/null >[2]/dev/null || echo $1^' is over'" >&4
    is_soon has_said "$1 is over"
}
wait_over() { wait_for "a menu leaves a process: $1" is_over "$1"; }
# Wait for the cross at the mouse, which a script that asks has there.
wait_asked() { wait_for "$1 does not ask" has_pixels $at_x,$at_y,$white $((at_x - 5)),$at_y,$white; }
# Wait until the command $1 succeeds at the machine's shell, and print the word $2 for it.
await() { shell "while(! $1 >/dev/null >[2]/dev/null) sleep 1; echo $2^' is so'" "$2 is so"; }

# A quick click is over before anybody can read the items, so the menu stays.  A menu that was late
# for the last try goes first, or what that asks for.
is_quick() {
    go 600 660; click 1; sleep 0.5
    go 800 600; click $right
    place_menu 6 800 600
    is_soon has_menu 4 && sleep 1 && has_menu 4
}
wait_for "the menu does not stay after a quick click" is_quick
keep_shot quick
go 600 660; click 1
wait_for "a press beside the menu does not remove it" has_no_menu 4
wait_over beside
# So it does when the button is held without a move, also at the top of the screen, where the menu is
# not around the mouse but has Delete there.
hold_still() {
    go 600 660; click 1; sleep 0.5
    go 700 45
    items=6 left=640 top=0
    echo "mouse_button $right" >&3
    is_soon has_menu 2; held=$?
    sleep 0.5
    echo "mouse_button 0" >&3
    [ $held = 0 ] && sleep 1 && has_menu 2
}
wait_for "a button that is held still chooses" hold_still
keep_shot still
go 600 660; click 1
wait_for "the menu at the top of the screen stays" has_no_menu 2
wait_over still
wait_for "the menu that is killed does not come" is_quick
shell "kill menu | rc; echo menu^' was killed'" "menu was killed"
wait_for "a menu that was killed is there" has_no_menu 4
wait_over killed
go 200 200
wait_for "the mouse is lost with a menu that was killed" is_current 1 killed
shell "before=\`{ps | wc -l}; echo all^' are counted'" "all are counted"

# Where the window is that New makes, and then Move, but for a pixel, as in `press`.
swept='^20[01] 44[01] 30[01] 20[01] ' moved='^24[01] 46[01] 30[01] 20[01] '
resized='^30[01] 40[01] 32[01] 24[01] '
choose 1 6 800 600 new
wait_asked New
press 200 440 201,441,$white 196,441,$white
go 500 640
echo "mouse_button 0" >&3
await "grep '$swept.*current' /mnt/*/wctl" new
wait_over new
enter_for_file "echo swept >/tmp/swept" /tmp/swept swept

choose 4 6 800 600 move
wait_asked Move
press 300 500 301,501,$white 296,501,$white
go 341 521
echo "mouse_button 0" >&3
await "grep '$moved.*current' /mnt/*/wctl" move
wait_for "the window is not where it was moved" has_pixels 239,600,$current 210,630,$background
wait_over move

choose 5 6 800 600 hide
wait_asked Hide
go 341 521; click $right
await "grep ' rc\$' /mnt/hidden" hide
wait_for "the window is there after Hide" has_pixels 239,600,$background
wait_over hide

# Two hidden windows with one name, which come back each by its number.
shell "echo rc >/mnt/1/label; echo hide >/mnt/1/wctl; echo both^' are hidden'" "both are hidden"
choose 6 8 800 600 first
await "grep 'visible current' /mnt/1/wctl" first
await "~ \`{grep -c ' rc\$' /mnt/hidden} 1" other
wait_over first
choose 7 7 800 600 second
await "grep '$moved.*current' /mnt/*/wctl" second
wait_over second

# The window is clicked, and then its new place is swept out.
choose 3 6 800 600 resize
wait_asked Resize
go 341 521; click $right
await "grep '/mnt/[s]weep' /proc/*/args" sweep
wait_asked "Resize for the place"
press 300 400 301,401,$white 296,401,$white
go 620 640
echo "mouse_button 0" >&3
await "grep '$resized.*current' /mnt/*/wctl" resize
wait_for "the window has not its new size" has_pixels 299,600,$current 621,600,$current 250,500,$background
wait_over resize
enter_for_file "echo sized >/tmp/sized" /tmp/sized sized

# What Resize shows when it is refused.
shell "echo resize 1 1 1 1 >/mnt/1/wctl >[2]/dev/null; echo refused^' with' \$status" \
    "refused with bad size or place for a window"

choose 2 6 800 600 delete
wait_asked Delete
go 341 521; click $right
await "! grep '$resized' /mnt/*/wctl" delete
wait_for "the window is there after Delete" has_pixels 299,600,$background
wait_over delete

choose 1 6 800 600 again
wait_asked "New again"
click 1
wait_for "the cross stays after a question was given up" has_pixels $((at_x - 5)),$at_y,$background
wait_over given-up
await "~ \`{ps | wc -l} \$before" "the number of processes"
go 200 200
wait_for "the mouse is lost after the menus" is_current 1 used

# New with as many windows as there can be shows what is wrong, until a click.
another="window -r 0 700 40 40 sleep 100000 >[2]/dev/null"
shell "while($another) {}; $another; echo no^' more:' \$status" \
    "no more: too many windows"
choose 1 6 800 600 full
wait_asked "New with too many windows"
press 200 440 201,441,$white 196,441,$white
go 500 640
echo "mouse_button 0" >&3
place_menu 1 500 640
wait_for "nothing shows that New failed" has_menu 0
keep_shot failed
go 800 600; click 1
wait_over failed
shell "kill sleep | rc; echo room^' again'" "room again"
await "~ \`{ps | wc -l} \$before" "the number after too many"

go 512 384
shell "menu \`{ls /bin} &; echo many^' items'" "many items"
wait_for "nothing says that items are left out" has_said "menu: no room on the screen for the last"
wait_for "no menu as high as the screen" has_pixels 440,15,$paper 440,755,$paper
keep_shot many
go 100 384; click 1
wait_over many

# The parts of the time from a press to the menu.  The clock is read twice before all else, and
# what is between those is what one small program takes.
put winmenu '#!/bin/rc'
put winmenu 'cat /dev/time >/tmp/t1'
put winmenu 'cat /dev/time >/tmp/t2'
shell "sed -e 's/menu New/menu -t New/' /rc/bin/winmenu >>$own/winmenu; echo clocks^' are in'" \
    "clocks are in"
for round in 1 2 3; do
    wait_for "no menu to time" is_quick
    go 600 660; click 1
    wait_over "round $round"
    shell "t=\`{cat /tmp/t1 /tmp/t2}; echo; echo clocks^$round \$t(3) \$t(7)" "clocks$round"
done
tr -d '\r' <"$dir/log" | awk '
    match($0, /menu: first .*/) {
        split(substr($0, RSTART), said, " ")
        first = said[3]; start = said[5]; window = said[7]; shown = said[9]
    }
    /^clocks[123] / {
        script = $2 / 1e6; small = $3 / 1e6 - script
        printf "desktop-check: a menu in %.0f ms: %.0f to the script\047s first program, %.0f for each" \
            " such program, %.0f to the menu\047s start, %.0f to its window, %.0f to its picture\n",
            shown - first, script - first, small, start - script - small, window - start, shown - window
    }'
shell "rm $own/winmenu; echo clocks^' are out'" "clocks are out"

# Hold the left button at $1, $2 and move to $3, $4, until the pixels after those are there, and
# let go then.  A press can come to the machine together with the move, and is then at its end.
# The shell's $win is the window.  A try that was only slow has resized it, so it gets its place
# back before the next.
pull() {
    from="$1 $2" to="$3 $4"
    shift 4
    tries=0
    is_pulled() {
        tries=$((tries + 1))
        if [ $tries -gt 1 ]; then
            pulls=$((pulls + 1))
            shell "echo resize $wide >\$win/wctl; echo place^' $pulls is back'" "place $pulls is back"
            what="no outline from $from to $to"
        fi
        go $from; sleep 0.3
        echo "mouse_button 1" >&3; sleep 0.3
        go $to
        is_soon has_pixels "$@" && return
        echo "mouse_button 0" >&3; sleep 1
        return 1
    }
    wait_for "no outline from $from to $to" is_pulled "$@"
    echo "mouse_button 0" >&3
}
pulls=0
# Have the shell's $win be the directory of the window at $wide, and print the word $1 then.
find_window() {
    shell "for(w in /mnt/[0-9]*) if(grep '^$wide ' \$w/wctl >/dev/null) win=\$w; echo $1^' is' \$win" \
        "$1 is /mnt/"
}
# Click twice at $1, $2, and again until the pixels after those are there.
click_twice() {
    go "$1" "$2"
    shift 2
    is_clicked() { click 1; click 1; is_soon has_pixels "$@"; }
    wait_for "two clicks on a title do nothing" is_clicked "$@"
}
grey=404040
# A line of 30 letters, of which each has a stem in its eighth column.
shell "for(i in 1 2 3) echo -n dddddddddd >>/tmp/long; echo >>/tmp/long; echo long^' line'" "long line"
wide="560 60 440 300"
shell "window -r $wide rc -c 'cat /tmp/long; sleep 100000'; echo text^' runs'" "text runs"
one_row="867,64,$white 587,84,$black 571,81,$white"
wait_for "the line is not in one row" has_pixels $one_row 1001,200,$current
find_window lines
pull 1001 200 761 200 758,300,$outline 759,100,$outline
wait_for "the text is not wrapped anew" has_pixels 757,64,$white 577,84,$white 677,84,$white \
    687,84,$black 571,101,$white 761,300,$current 880,250,$background
keep_shot narrow
click_twice 660 45 309,30,$white 1,400,$current 1023,400,$current 1000,10,$current 500,760,$black
keep_shot whole
await "grep '^2 26 1020 740 visible current' /mnt/*/wctl" whole
click_twice 660 0 677,84,$white 761,300,$current 880,250,$background 1,400,$background
await "grep '^560 60 200 300 visible current' /mnt/*/wctl" back
shell "kill sleep | rc; echo text^' is over'" "text is over"
wait_for "the window with the text stays" has_pixels 561,300,$background

shell "window -r $wide fbflip 100000000; echo drawing^' runs'" "drawing runs"
wait_for "nothing is drawn" has_pixels 980,300,$grey 562,350,$grey
find_window drawing
pull 1001 361 901 461 898,300,$outline 700,459,$outline
wait_for "the program does not draw in the new size" has_pixels 890,450,$grey 570,450,$grey \
    901,300,$current 980,300,$background
keep_shot drawn
click_twice 660 45 1000,700,$grey 10,700,$grey 1,400,$current
click_twice 660 10 890,450,$grey 901,300,$current 1000,700,$background
await "ps | grep fbflip" drawing
shell "kill fbflip | rc; echo drawing^' is over'" "drawing is over"
wait_for "the window with the drawing stays" has_pixels 570,450,$background

draw_text="{cat /tmp/long; while(! test -f /tmp/more) sleep 1; cat /tmp/long; sleep 100000} | fbtext"
shell "window -r $wide rc -c '$draw_text'; echo fbtext^' runs'" "fbtext runs"
wait_for "fbtext shows nothing" has_pixels 857,64,$white 577,84,$black
find_window fbtext
shell "echo resize 560 60 200 300 >\$win/wctl; >/tmp/more; echo fbtext^' goes on'" \
    "fbtext goes on"
wait_for "fbtext does not go on in the new size" has_pixels 757,64,$white 757,84,$white \
    657,104,$white 667,104,$black 880,250,$background
keep_shot fbtext
shell "kill sleep | rc; echo fbtext^' is over'" "fbtext is over"
wait_for "the window of fbtext stays" has_pixels 561,300,$background
go 200 200
wait_for "the mouse is lost after the new sizes" is_current 1 sized

# The shell's prompt is two columns, and then comes what is typed.  Its cursor is a block.
place="560 60 440 300"
shell "window -r $place -l shell; while(! grep '^560 60 .*current' /mnt/*/wctl >/dev/null >[2]/dev/null) sleep 1; echo shell^' is there'" \
    "shell is there"
shell "for(w in /mnt/[0-9]*) if(grep '^560 60 ' \$w/wctl >/dev/null >[2]/dev/null) echo the^' shell has' \$w" \
    "the shell has /mnt/"
number=$(tr -d '\r' <"$dir/log" | sed -n 's|.*the shell has /mnt/\([0-9]*\)$|\1|p')
wait_for "the shell shows no prompt" has_pixels 591,61,$white 601,61,$black
# The stem of the d, and the cursor after it.
shows_text() {
    echo "sendkey ctrl-u 20" >&3
    sleep 0.05
    type_text pwd
    is_soon has_pixels 617,64,$white 621,61,$white 631,61,$black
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

# In a shell of another user ^C ends one command after the other, and the owner's shell stays out of it until
# that one is left: else both would read what is typed.
watch_for "shell of none" "ps | grep '^none.* rc'"
enter "none" has_said "shell of none came"
for number_typed in 4711 4712 4713; do
    watch_for "sleep $number_typed" "ps | grep '^none.* sleep'"
    enter "sleep $number_typed" has_said "sleep $number_typed came"
    interrupt $number_typed "the sleep $number_typed of none"
done
echo "while(ps | grep '^none.* rc' >/dev/null) sleep 1; echo none^' is left'" >&4
again=
enter "exit" has_said "none is left"
again=ctrl-c
enter_for_file "echo back >/tmp/back" /tmp/back back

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
        has_pixels 591,$y,$white 601,$y,$black 980,300,$black && return
    done
    return 1
}
wait_for "the text is not there again" has_prompt
enter_for_file "echo again >/tmp/again" /tmp/again again

# A command that one window shows is copied there and run in the shell of the other.
selected=305888 bar=404850 view=a8b0b8
shell "echo 'echo copied >/tmp/copied' >/tmp/command; window -r 20 60 500 200 rc -c 'cat /tmp/command; sleep 100000'; echo command^' runs'" \
    "command runs"
wide="20 60 500 200"
wait_for "the command is not shown" has_pixels 31,81,$white 22,70,$view 519,45,$current
find_window command
source=$(tr -d '\r' <"$dir/log" | sed -n 's|.*command is /mnt/\([0-9]*\)$|\1|p')
# Two clicks beside the end of the line select it, without the prompt's cursor below.
click_twice 450 70 30,61,$selected 268,61,$selected 271,61,$black
button=$middle
choose 2 5 300 200 snarf
await "~ \`{cat \$win/snarf} copied" snarf
wait_over snarf
# Click in the shell's window until it is the current one, and type an Enter until the line ran.
press_enter() { echo "sendkey ret 40" >&3; is_soon has_said "$1 came"; }
go 800 200
wait_for "the shell is not the current window" is_current $number shell
choose 4 5 800 200 paste
wait_over paste
shell "if(! test -f /tmp/copied) echo nothing^' ran yet'" "nothing ran yet"
watch_for paste "~ \`{cat /tmp/copied} copied"
wait_for "what is pasted does not run" press_enter paste
shell "rm /tmp/copied; echo copy^' is gone'" "copy is gone"
choose 5 5 800 200 send
await "~ \`{cat /tmp/copied} copied" send
wait_over send

# Near the lower edge of the screen the menu has Send under the mouse.  A second click there runs
# nothing, and one after a move does.
shell "echo move 560 460 >/mnt/$number/wctl; echo 'echo edge >/tmp/edge' >/mnt/$number/snarf; echo edge^' is set'" \
    "edge is set"
is_unsent() {
    go 620 480; click 1; sleep 0.5
    items=5 left=740 top=614
    go 800 740; click $middle
    is_soon has_menu 5 || return 1
    sleep 0.5
    click $middle
    sleep 1 && has_menu 5
}
wait_for "a second click near the lower edge chooses" is_unsent
keep_shot edge
shell "if(! test -f /tmp/edge) echo nothing^' at the edge'" "nothing at the edge"
go 800 752
is_sent() { click $middle; is_soon has_no_menu 5; }
wait_for "a click after a move chooses nothing" is_sent
await "~ \`{cat /tmp/edge} edge" edge
wait_over edge
shell "echo move 560 60 >/mnt/$number/wctl; echo moved^' back'" "moved back"
wait_for "the shell is not back" has_pixels 559,200,$current

# A line that is longer than one can be is refused, which a menu of one item says.
shell "s=xxxxxxxx; for(i in 1 2 3 4 5) s=\$s^\$s; echo -n \$s^y >/mnt/$number/snarf; echo long^' is set'" "long is set"
for refused in 4 5; do
    choose $refused 5 800 200 "long$refused"
    error=$((top + 30 * refused - 20))
    wait_for "no error for a long line" \
        has_pixels 830,$((error - 18)),$black 830,$((error - 16)),$background 830,$((error - 13)),$paper
    keep_shot "refused$refused"
    is_read() { click 1; is_soon has_pixels 830,$((error - 16)),$black 830,$((error - 13)),$black; }
    wait_for "the error stays" is_read
    wait_over "refused$refused"
done

# A paste that waits, as nobody reads, ends with ^C, and its lines run nowhere.
shell "echo 'echo strayed >>/tmp/strayed' >/tmp/lines; for(i in 1 2 3 4 5 6 7 8) {cat /tmp/lines /tmp/lines >/tmp/twice; cp /tmp/twice /tmp/lines}; cp /tmp/lines /mnt/$number/snarf; echo lines^' are set'" \
    "lines are set"
watch_for "a sleep" "grep 100001 /proc/*/args"
enter "sleep 100001" has_said "a sleep came"
shell "echo paste >/mnt/$number/wctl; echo paste^' waits'" "paste waits"
shell "echo paste >/mnt/$number/wctl" "another paste waits for a reader"
interrupt 100001 "a sleep"
enter_for_file "echo calm >/tmp/calm" /tmp/calm calm
shell "if(! test -f /tmp/strayed) echo no^' line strayed'" "no line strayed"

# A paste of 140 KB, which goes on as it is read, is all there.
shell "for(i in 1 2 3 4 5 6 7 8 9) for(j in 1 2 3 4 5 6 7 8 9) echo line \$i \$j of what is pasted >>/tmp/long2; for(i in 1 2 3 4 5 6) {cat /tmp/long2 /tmp/long2 >/tmp/twice; cp /tmp/twice /tmp/long2}; cp /tmp/long2 /mnt/$number/snarf; echo pages^' are set'" \
    "pages are set"
watch_for "a reader" "grep /dev/cons /proc/*/args"
enter "cat /dev/cons >/tmp/pasted" has_said "a reader came"
shell "echo paste >/mnt/$number/wctl; echo pages^' are pasted'" "pages are pasted"
await "~ \`{cat /tmp/pasted | wc -c} \`{cat /tmp/long2 | wc -c}" aslong
interrupt /dev/cons "a reader"
# A variable holds less than that, so none is used.
shell "sed 's/line 5 5 /line 5 6 /' /tmp/long2 >/tmp/other; fn same {ifs=() ~ \`{cat \$1} \`{cat \$2}}; if(same /tmp/pasted /tmp/long2 && ! same /tmp/pasted /tmp/other) echo pages^' are the same'" \
    "pages are the same"

# Shift and the right button are the middle one.
is_shifted() {
    go 600 660; click 1; sleep 0.5
    echo "sendkey shift 4000" >&3; sleep 1
    go 800 200; click $right
    place_menu 5 800 200
    is_soon has_menu 3
}
wait_for "Shift does not make the right button the middle one" is_shifted
go 600 660; click 1
wait_over shifted

# Press at $1, $2 and move to $3, $4, until the pixels after those are there, and let go then.
sweep_text() {
    from="$1 $2" to="$3 $4"
    shift 4
    is_swept() {
        echo "mouse_button 0" >&3
        go $from; sleep 0.3
        echo "mouse_button 1" >&3; sleep 0.3
        go $to
        is_soon has_pixels "$@"
    }
    wait_for "nothing is selected from $from to $to" is_swept "$@"
    echo "mouse_button 0" >&3
}
go 450 230
wait_for "the command is not the current window" is_current "$source" command
sweep_text 81 70 124 72 80,61,$selected 118,61,$selected 121,61,$black 78,61,$black
button=$middle
choose 2 5 300 200 part
await "~ \`{cat \$win/snarf} copi" part
wait_over part
shell "kill sleep | rc; echo command^' is over'" "command is over"

# The scroll bar, and all the text of a window.
shell "echo first >/tmp/many; for(i in 1 2 3 4 5 6 7 8 9) for(j in 1 2 3 4 5 6 7 8 9) echo line \$i \$j >>/tmp/many; window -r 20 60 500 200 rc -c 'cat /tmp/many; sleep 100000'; echo many^' lines'" \
    "many lines"
wait_for "the text does not end" has_pixels 22,62,$bar 22,258,$view 31,241,$white 519,45,$current
find_window many
shell "a=\`{cat \$win/text}; b=\`{cat /tmp/many}; if(~ \$\"a \$\"b) echo all^' the text'" "all the text"
# Hold the button $1 in the bar at $2 until the pixels after that are there.
hold_in_bar() {
    held=$1
    go 25 "$2"
    shift 2
    is_held() {
        echo "mouse_button 0" >&3; sleep 0.3
        echo "mouse_button $held" >&3
        is_soon has_pixels "$@"
    }
    wait_for "the button $held in the scroll bar" is_held "$@"
    echo "mouse_button 0" >&3
}
hold_in_bar 1 200 22,62,$view 22,258,$bar 31,241,$black
keep_shot bar
hold_in_bar $right 200 22,62,$bar 22,258,$view 31,241,$white
hold_in_bar $middle 62 22,62,$view 22,258,$bar
hold_in_bar $middle 255 22,62,$bar 22,258,$view

# A program puts the mouse at a place in its window, from where it goes on.
shell "echo m 300 100 >\$win/mouse; echo mouse^' is moved'" "mouse is moved"
wait_for "the mouse is not where a program put it" has_pixels 320,160,$black 321,161,$white
at_x=320 at_y=160
go 420 210
wait_for "the mouse does not go on from there" has_pixels 420,210,$black 421,211,$white
shell "kill sleep | rc; echo many^' are over'" "many are over"
shell "window nosuch" "window: nosuch: "
# A button is held when the window system ends, and is up when the next one is there.  A process
# that ends before its line of `kill` keeps the shell from those after it, so there are more tries.
go 800 200
wait_for "the shell is not the current window" is_current $number held
sweep_held() {
    echo "mouse_button 0" >&3; go 700 90; sleep 0.3
    echo "mouse_button 1" >&3; sleep 0.3
    go 750 210
    is_soon has_pixels 571,141,$selected
}
wait_for "no text is selected" sweep_held
shell "while(ps | grep wsys >/dev/null) {kill wsys | rc; sleep 1}; echo wsys^' is gone'" "wsys is gone"
types() {
    for key in f r minus e e; do echo "sendkey $key 40" >&3; sleep 0.1; done
    grep -qF "fr-ee" "$dir/log"
}
wait_for "the console has no keyboard" types

# The keys that were typed are on the shell's line yet.
printf '\025' >&4
# Two logins at once start one window system, and one just after another was killed starts its own.
all_back() {
    shell "while(! mount /srv/wsys /mnt >[2]/dev/null || ! test -d /mnt/2) sleep 1; echo $1^' is back'" \
        "$1 is back"
}
shell "wsys -i winstart & wsys -i winstart; wait; echo; echo started^' again'" "started again"
all_back all
shell "kill wsys | rc; wsys -i winstart; echo; echo started^' at once'" "started at once"
all_back everything
echo "mouse_button 0" >&3
at_x=512 at_y=384
go 150 150
wait_for "the mouse is lost with a button that was held" is_current 1 freed
go 600 450
wait_for "the mouse stays with a window" is_current 2 other
has_said "wsys: /" && fail "a window system that starts beside another says so"
shell "window -r 20 520 300 200 cat /dev/zero; window -r 340 520 200 200 fbflip 100000; echo busy^' windows'" \
    "busy windows"
echo "fn sigexit {for(i in 1 2 3) {echo bye^' of the window' \$i >'#c/cons'; ls / >/dev/null}}" >&4
shell "window -r $place; echo last^' window'" "last window"
wait_for "the last window is not the current one" has_pixels 559,200,$current
enter halt has_said "init: all memory was given back"
has_said "bye of the window 3" || fail "halt keeps a shell in a window from its sigexit"
grep -qi panic "$dir/log" && fail "panic"
echo "desktop-check: ok"
