#!/bin/sh
# Boot the aarch64 kernel on QEMU's virt machine with a disk, and edit files with acme in a
# window, with the machine's USB mouse and keyboard, by QEMU's monitor.
# usage: acme-check.sh [windows]
# With `windows` it does what acme-windows.sh says, and else this:
# Passes when a file is opened from a directory by the mouse, changed, saved and undone; one
# that somebody else changed, and text that isn't saved, need to be asked for twice; a file of
# 2 MB on the disk is saved with 200 quick keys in it, in order; a file that is bound to another
# and one in directories that are bound together stay where they are; keys that are typed after a
# click while a file is saved go to the text that was clicked; button 3 at a line of grep opens the
# file there, and three clicks at one word go to three places; Edit replaces and deletes all
# matches, one Undo takes that back, a loop that writes files ends, and programs that it runs sort
# lines or read some; and no process of acme is left after Exit, a kill of all or only the first,
# and when its window is deleted.  Commands run from tags too: `ls` and `grep -n` print to a window, a selection is piped through a sort and that is
# undone, two on one selection don't both replace it, 200 KB go through `cat`, `$%` has the name of
# the file, keys and Kill work while a command prints without end, also with `&`, no command is
# left after Exit and a kill, and what one left behind doesn't keep the window.
# What is typed in a window made by Zerox is in the other too, Putall saves it once for both, and after
# Dump, which saves no file, and Exit, `acme -l` shows both windows with the text that wasn't saved.
# A text that isn't saved when the window is deleted or acme killed comes back with `acme -l` too.
# Commands have the editor's files: a script makes a window by /mnt/acme/new, writes its tag and body,
# has its events, does one itself and writes another back; two acmes have each their own, and a read
# that waits for an event ends with an error when acme ends by Exit, an event or a kill; one acme in another
# has its own files in /dev; and without the process that takes the requests acme says so and goes on.
# With KEEP_SHOT the last screenshot is kept in that file when the check fails.  With KEEP_RUN one of
# the output of `grep -n` is, with KEEP_EDIT the one after the first Edit, and with KEEP_LOAD the one
# after `acme -l`, and with KEEP_LOST the one without the files.  EDIT_LINES says how many
# lines the loop has, as "3000 24000", and has the times printed.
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
limit=${BOOT_TIMEOUT:-240}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"
mkdir "$dir/files"
seq -f "line %g of a file that is so long that its lines are many" 32000 >"$dir/files/big"
head -n 3200 "$dir/files/big" >"$dir/files/middle"
seq 20 | sed '12s/.*/ needle/; 14s/.*/word/; 17s/.*/word/; 19s/.*/word/' >"$dir/files/c"
cat >"$dir/files/script" <<'end of script'
# A window of its own, with a command in its tag that this script does, and all others done as ever.
x=`{cat /mnt/acme/new/ctl}
w=/mnt/acme/$x(1)
echo name /tmp/t/made >$w/ctl
echo -n Hello >$w/tag
{ echo line 1; echo line 2; echo line 3 } >$w/body
echo clean >$w/ctl
fn next { e=`{sed -n '/^M[xXlL]/{p;q;}'} }
{
	echo $x(1) >/tmp/id
	next
	while(! ~ $#e 0) {
		if(~ $e(5) Hello) {
			echo 2 >$w/addr
			echo two >$w/data
			echo again >/dev/cons
			echo clean >$w/ctl
			cat /dev/index >/tmp/index
			cat $w/body >/tmp/seen
		}
		if not echo $e(1) $e(2) >$w/event
		next
	}
	echo over >/tmp/over
} <$w/event
end of script
cat >"$dir/files/leave" <<'end of script'
# Have the editor end by an event, while something waits for one.
x=`{cat /mnt/acme/new/ctl}
w=/mnt/acme/$x(1)
echo -n Exit >$w/body
echo clean >$w/ctl
cat $w/event >/tmp/events &
sleep 1
echo MX0 4 >$w/event
end of script
echo 'window -r 10 30 1000 700 acme b' >"$dir/files/nest"
cat >"$dir/files/left" <<'end of script'
# Wait for an event that never comes, in a note group that acme doesn't know.
rfork s
cat /dev/new/event
echo over >$1
end of script
cargo xtask mkfs "$dir/disk" 32M "$dir/files" >/dev/null 2>&1 || { echo "acme-check: no image"; exit 1; }
args=$(cargo xtask qemu-args --arch aarch64 --machine virt --no-windows --disk "$dir/disk") || exit 1
part=${1:-}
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
    echo "acme-check: $1"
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
        sleep 0.05
    done
}

# Type the line $1 at the shell, and wait for the text $2, which the line must not hold.
shell() {
    echo "$1" >&4
    wait_for "no \"$2\"" grep -qaF "$2" "$dir/log"
}

# Wait in the shell until the command $1 succeeds, and fail with the text $2.  Each has a number.
count=0
until_shell() {
    count=$((count + 1))
    echo "while(! $1) sleep .1; echo reach^'ed' $count" >&4
    wait_for "$2" grep -qaF "reached $count" "$dir/log"
}

# Take a screenshot, and see whether each argument, as x,y,rrggbb, is a pixel of it.
has_pixels() {
    rm -f "$dir/shot.ppm"
    echo "screendump $dir/shot.ppm" >&3
    header=$(printf 'P6\n1024 768\n255\n' | wc -c)
    size=$((header + 1024 * 768 * 3))
    until [ "$(wc -c <"$dir/shot.ppm")" -eq $size ]; do
        [ "$(date +%s)" -ge "$end" ] && return 1
        sleep 0.02
    done
    for wanted; do
        x=${wanted%%,*} y=${wanted#*,}
        y=${y%,*}
        at=$((header + (y * 1024 + x) * 3))
        got=$(od -An -v -tx1 -j $at -N 3 "$dir/shot.ppm" | tr -d ' \n')
        [ "$got" = "${wanted##*,}" ] || return 1
    done
}

# Move the mouse to $1, $2 and see it there.
mouse_x=512 mouse_y=384
go() {
    echo "mouse_move $(($1 - mouse_x)) $(($2 - mouse_y))" >&3
    mouse_x=$1 mouse_y=$2
    wait_for "no cursor at $1 $2" has_pixels "$1,$2,000000" "$(($1 + 1)),$(($2 + 1)),ffffff"
}

# See that acme has moved the mouse to the character whose left upper corner is $1, $2.
expect_moved() {
    mouse_x=$(($1 + 5)) mouse_y=$(($2 + 10))
    wait_for "the mouse is not moved to $mouse_x $mouse_y" \
        has_pixels "$mouse_x,$mouse_y,000000" "$((mouse_x + 1)),$((mouse_y + 1)),ffffff"
}

# Click a button at a place.  The monitor has 4 for the middle one and 2 for the right.
left=1 middle=4 right=2
click() {
    go "$2" "$3"
    echo "mouse_button $1" >&3
    echo "mouse_button 0" >&3
}

# Click the middle button at the word $3 of the tag at the height $2 that says $1.
run() {
    before=${1%%"$3"*}
    click $middle $((26 + 10 * ${#before} + 15)) $(($2 + 10))
}

type_keys() {
    for key; do echo "sendkey $key 10" >&3; done
}

# Type the text $2 in the tag at the height 74, after the text $1, and then Escape, which selects
# it.  QEMU keeps some 16 keys that the machine hasn't asked for, so the caret is waited for, but not
# after the first one, where the mouse may cover it.
type_text() {
    place=${#1} rest=$2
    while [ -n "$rest" ]; do
        c=${rest%"${rest#?}"} rest=${rest#?} place=$((place + 1))
        case $c in
        ' ') c=spc ;; ,) c=comma ;; D) c=shift-d ;; E) c=shift-e ;; P) c=shift-p ;; Z) c=shift-z ;; -) c=minus ;; .) c=dot ;; /) c=slash ;;
        '|') c=shift-less ;; '<') c=shift-comma ;; '>') c=shift-dot ;;
        '$') c=shift-4 ;; %) c=shift-5 ;; '&') c=shift-7 ;;
        esac
        type_keys "$c"
        if [ $((place % 6)) -eq 0 ] && [ $place -gt $((${#1} + 1)) ] || [ -z "$rest" ]; then
            x=$((26 + place % 48 * 10)) y=$((74 + place / 48 * 20))
            wait_for "\"$2\" is not typed" has_pixels $x,$((y + 1)),000000 $x,$((y + 18)),000000
        fi
    done
    type_keys esc
}

# Run the command $2, written at the end of the tag at the height 74 that says $1.  A click there
# comes first if $3 is given, and otherwise it takes the place of the one before.
command() {
    end_x=$((26 + 10 * ${#1}))
    [ -n "${3:-}" ] && click $left $end_x 84
    go $((end_x + 5)) 84
    type_text "$1" "$2"
    wait_for "$2 is not selected" has_pixels "$((end_x + 9)),75,98dce8"
    click $middle $((end_x + 5)) 84
}

tag=e4f8fc body=fffee6 blank=f4f4f0 filled=101870 selection=ece494
# Open the files $1 in a new window, whose first tag is at the height 74.
start() {
    echo "window -r 10 30 1000 700 acme $1 &" >&4
    wait_for "no window for $1" has_pixels 500,84,$tag "16,84,ffffff" 800,400,$blank
}

wait_for "no shell was started" grep -qF 'init: starting rc' "$dir/log"
shell "acme" "acme: no window: run it as"
shell "wsys && mount /srv/wsys /mnt && echo windows^' can come'" "windows can come"
shell "fn has { x=\`{cat \$1}; ~ \$\"x \$2 }; echo can^' look'" "can look"
shell "fn gone { ! ps | grep acme >/dev/null }; echo can^' count'" "can count"
shell "mkdir /tmp/t /tmp/t/s; echo one >/tmp/t/a; cd /tmp/t; echo files^' are there'" "files are there"

if [ "$part" = windows ]; then
    . spike/acme-windows.sh
    exit
fi

# A directory, and in it the file a, which gets the room under the names.
echo "window -r 10 30 1000 700 acme &" >&4
wait_for "no directory is shown" has_pixels 500,84,$tag 500,400,$body 800,400,$blank
click $right 30 104
top=196
box="16,$((top + 10))"
wait_for "the file is not opened" has_pixels "500,$((top + 10)),$tag" "$box,ffffff" "500,$((top - 1)),404048"
expect_moved 26 $((top + 20))

go 200 600
type_keys x y ret
wait_for "typing changes nothing" has_pixels "$box,$filled"
run "/tmp/t/a Del Snarf Undo Put" $top Put
until_shell "has a 'xy one'" "Put wrote nothing"
wait_for "Put leaves the text unsaved" has_pixels "$box,ffffff"
run "/tmp/t/a Del Snarf Undo" $top Undo
wait_for "Undo changes nothing" has_pixels "$box,$filled"
run "/tmp/t/a Del Snarf Redo Put" $top Put
until_shell "has a one" "Undo was not saved"

# Somebody else changes the file: Put says so in the second column, and the next one writes.
shell "echo other >a; echo they^' wrote'" "they wrote"
go 200 600
type_keys z ret
wait_for "typing changes nothing" has_pixels "$box,$filled"
run "/tmp/t/a Del Snarf Undo Put" $top Put
wait_for "nothing is said of the change" has_pixels 1000,84,$tag 800,400,$body
shell "has a other && echo still^' theirs'" "still theirs"
run "/tmp/t/a Del Snarf Undo Put" $top Put
until_shell "has a 'z one'" "the second Put wrote nothing"

# The first Exit says what isn't saved, and the second ends all.
go 200 600
type_keys q
wait_for "typing changes nothing" has_pixels "$box,$filled"
said() { has_pixels 1000,84,$tag && od -An -v -tx1 -j "$header" -N $((1024 * 170 * 3)) "$dir/shot.ppm" | cksum; }
before=$(said)
changed() { [ "$(said)" != "$before" ]; }
run "Newcol Kill Exit" 30 Exit
wait_for "Exit says nothing" changed
shell "if(! gone) echo it^' is there'" "it is there"
run "Newcol Kill Exit" 30 Exit
until_shell gone "Exit leaves a process"
wait_for "the window is still there" has_pixels 500,400,304050

# 200 keys, 8 of them at once, as QEMU keeps no more that the machine hasn't asked for.  The
# caret goes through rows of 48 columns.
start /n/disk/big
go 200 600
typed=0
while [ $typed -lt 200 ]; do
    for key in a b 1 2 c d 3 4; do echo "sendkey $key 1" >&3; done
    typed=$((typed + 8))
    x=$((26 + typed % 48 * 10)) y=$((94 + typed / 48 * 20))
    wait_for "not all keys come" has_pixels $x,$((y + 1)),000000 $x,$((y + 18)),000000
done
run "/n/disk/big Del Snarf Undo Put" 74 Put
wait_for "the large file is not saved" has_pixels 16,84,ffffff
size=$(($(wc -c <"$dir/files/big") + 200))
shell "p=ab12cd34; p=\$p^\$p^\$p^\$p^\$p; p=\$p^\$p^\$p^\$p^\$p; echo keys^' are known'" "keys are known"
until_shell "grep '^'^\$p^'line 1 of' /n/disk/big >/dev/null" "the keys are not in order"
until_shell "{wc /n/disk/big | grep '^ *32000 .* $size ' >/dev/null}" "the large file is not whole"
until_shell "{! ls /n/disk | grep '~' >/dev/null}" "Put left a file behind"

shell "kill acme | rc; echo all^' were killed'" "all were killed"
until_shell gone "a kill leaves a process"

# While a file of 8 MB is saved, which the red word at the right says, the text under it is clicked
# and gets the keys.  The window system has passed the click on when it shows the next move.
shell "cd /n/disk; cat big big big big >b; cd /tmp/t; echo large^' is made'" "large is made"
echo "window -r 10 30 1000 700 acme /n/disk/b a &" >&4
wait_for "no two files are shown" has_pixels 500,84,$tag "16,84,ffffff" "16,413,ffffff"
go 200 200
type_keys x
wait_for "typing changes nothing" has_pixels "16,84,$filled"
run "/n/disk/b Del Snarf Undo Put" 74 Put
is_saving() { has_pixels 985,31,a81818 || has_pixels "16,84,ffffff"; }
wait_for "nothing says that a file is saved" is_saving
click $left 200 600
go 210 610
type_keys y z
wait_for "the 8 MB are not saved" has_pixels "16,84,ffffff" 985,31,$tag
wait_for "the keys went elsewhere" has_pixels "16,413,$filled" "16,84,ffffff"
shell "kill acme | rc; echo these^' were killed'" "these were killed"
until_shell gone "a kill leaves a process"

# Button 3 at a line that grep printed opens the file there, and has the line selected.  Three
# clicks at one word go to the next one, the one after it, and around the end to the word itself.
shell "cp /n/disk/c c; grep -n needle c /dev/null >g; has g 'c:12: needle' && echo g^' is made'" "g is made"
row() { echo $((top + 20 + 20 * ($1 - 1) + 1)); }
start g
click $right 50 104
wait_for "line 12 is not selected" has_pixels "500,$((top + 10)),$tag" "26,$(row 12),$selection" \
    "26,$(row 11),$body" "26,$(row 13),$body"
expect_moved 26 $(($(row 12) - 1))
click $right 40 $(($(row 14) + 9))
wait_for "the next word is not found" has_pixels "26,$(row 17),$selection" "26,$(row 14),$body"
expect_moved 26 $(($(row 17) - 1))
click $right 40 $(($(row 14) + 9))
wait_for "the word after it is not found" has_pixels "26,$(row 19),$selection" "26,$(row 17),$body"
expect_moved 26 $(($(row 19) - 1))
click $right 40 $(($(row 14) + 9))
wait_for "the first word is not found again" has_pixels "26,$(row 14),$selection" "26,$(row 19),$body"
expect_moved 26 $(($(row 14) - 1))
shell "kill acme | rc; echo finders^' were killed'" "finders were killed"
until_shell gone "a kill leaves a process"

# Two commands of Edit are typed in the tag, each after all that is there, and run by a sweep.
# One Undo takes back all that the second did.  The right column goes first, so that the tag has room.
shell "{ echo a cat; echo a bat } >e; echo e^' is made'" "e is made"
start e
click $middle 760 62
wait_for "Delcol leaves the column" has_pixels 800,84,$tag 800,400,$body
edit_with() {
    before=$1 command=$2
    shift 2
    click $left 900 84
    type_keys "$@"
    wait_for "the command is not typed" has_pixels $((26 + 10 * (${#before} + ${#command}))),84,000000
    go $((26 + 10 * ${#before} + 2)) 84
    echo "mouse_button $middle" >&3
    go $((26 + 10 * (${#before} + ${#command}) + 3)) 84
    echo "mouse_button 0" >&3
}
edit_with "/tmp/t/e Del Snarf | Look " "Edit ,s/a/b/g" shift-e d i t spc comma s slash a slash b slash g
wait_for "Edit changes nothing" has_pixels "16,84,$filled"
[ -z "${KEEP_EDIT:-}" ] || cp "$dir/shot.ppm" "$KEEP_EDIT"
run "/tmp/t/e Del Snarf Undo Put" 74 Put
until_shell "has e 'b cbt b bbt'" "Edit ,s has not replaced all"
edit_with "/tmp/t/e Del Snarf Undo | Look Edit ,s/a/b/g" " Edit ,x/b/ d" \
    spc shift-e d i t spc comma x slash b slash spc d
wait_for "Edit changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/e Del Snarf Undo Put" 74 Put
until_shell "has e 'ct t'" "Edit ,x has not deleted all"
run "/tmp/t/e Del Snarf Undo" 74 Undo
wait_for "Undo changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/e Del Snarf Undo Redo Put" 74 Put
until_shell "has e 'b cbt b bbt'" "one Undo is not enough"
shell "kill acme | rc; echo editors^' were killed'" "editors were killed"
until_shell gone "a kill leaves a process"

# Edit is to write the file for each of 24000 lines, and gives up long before.  A key that is typed
# meanwhile is there after that.
for lines in ${EDIT_LINES:-24000}; do
    shell "{ for(i in 1 2 3 4 5 6) echo a } >e; echo six^' are made'" "six are made"
    n=6
    while [ $n -lt "$lines" ]; do
        shell "cat e e >z; cp z e; echo there^' are' $((n * 2))" "there are $((n * 2))"
        n=$((n * 2))
    done
    shell "rm z; echo z^' is' gone $lines" "z is gone $lines"
    start e
    click $middle 760 62
    wait_for "Delcol leaves the column" has_pixels 800,84,$tag 800,400,$body
    edit_with "/tmp/t/e Del Snarf | Look " "Edit ,x w z" shift-e d i t spc comma x spc w spc z
    begun=$(date +%s%N)
    click $left 900 104
    type_keys b
    wait_for "Edit does not end" has_pixels "16,84,$filled"
    [ -z "${EDIT_LINES:-}" ] || echo "acme-check: $n lines: $((($(date +%s%N) - begun) / 1000000)) ms"
    until_shell "~ \`{sed 1q z} a" "Edit has written nothing"
    shell "kill acme | rc; echo writers^' were killed' $lines" "writers were killed $lines"
    until_shell gone "a kill leaves a process"
done
shell "rm e z; echo no^' file is left'" "no file is left"

# A path that is bound to a file in another directory, and a file whose directory has another
# before it that takes new files.
shell "mkdir x y; echo one >x/f; echo no >y/f; bind x/f y/f; echo f^' is bound'" "f is bound"
start y/f
go 200 600
type_keys b ret
wait_for "typing changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/y/f Del Snarf Undo Put" 74 Put
until_shell "has x/f 'b one'" "a bound file is not written"
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff"
until_shell "{~ \`{ls y | wc -l} 1}" "Put left a file beside a bound one"
shell "unmount y/f; has y/f no && echo y^' has its own'" "y has its own"
shell "kill acme | rc; echo it^' was killed'" "it was killed"
until_shell gone "a kill leaves a process"
# First y has a file f too, which that of x hides, and then none.
for how in -ac -bc; do
    shell "bind $how y x; echo bound^' with' $how" "bound with $how"
    start x/f
    go 200 600
    type_keys u ret
    wait_for "typing changes nothing" has_pixels "16,84,$filled"
    run "/tmp/t/x/f Del Snarf Undo Put" 74 Put
    wait_for "Put leaves the text unsaved with $how" has_pixels "16,84,ffffff"
    shell "unmount y x; ~ \`{sed 1q x/f} u && ~ \`{ls x | wc -l} 1 && echo stayed^' with' $how" "stayed with $how"
    shell "kill acme | rc; echo killed^' with' $how" "killed with $how"
    until_shell gone "a kill leaves a process"
    shell "rm -f y/f; ~ \`{ls y | wc -l} 0 && echo cleared^' with' $how" "cleared with $how"
done
start a
shell "x=\`{ps | grep acme}; kill -x \$x(1); echo one^' was killed'" "one was killed"
until_shell gone "the end of the first process leaves another"
start a
shell "for(w in /mnt/[0-9]*) echo delete >\$w/wctl; echo it^' was deleted'" "it was deleted"
until_shell gone "a window that is deleted leaves a process"

# Commands.  There is no sort and no yes on the machine, so the shell brings them for acme.  A
# command runs when a shell has it as an argument.
shell "fn sort { rm -rf /tmp/s; mkdir /tmp/s; for(i in \`{cat}) touch /tmp/s/\$i; cd /tmp/s; ls }; echo it^' sorts'" "it sorts"
shell "fn yes { while() cat /n/disk/middle }; echo it^' prints'" "it prints"
shell "fn slow { cat; sleep 4; echo end }; echo it^' is slow'" "it is slow"
shell "many=/n/disk/big; for(i in 1 2) many=(\$many \$many \$many \$many); echo so^' many'" "so many"
shell "fn many { cat \$many \$many \$many }; echo and^' more'" "and more"
shell "fn runs { {for(i in /proc/*/args) {cat \$i; echo}} >[2]/dev/null | grep '^[^ ]*'^\$1 >/dev/null }; echo it^' looks'" "it looks"
shell "rm -rf x y c g; {echo b; echo c; echo a} >a; echo there^' is text'" "there is text"
# Edit has the lines sorted, and one Undo takes that back.  It sends two of them to wc, which prints to
# a new window in the other column, or to a file.
start a
command "/tmp/t/a Del Snarf | Look " "Edit ,|sort" first
wait_for "Edit ,|sort changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Undo Put" 74 Put
until_shell "has a 'a b c'" "Edit ,|sort does not sort"
run "/tmp/t/a Del Snarf Undo" 74 Undo
wait_for "Undo changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Redo Put" 74 Put
until_shell "has a 'b c a'" "one Undo leaves something of Edit ,|sort"
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff" 800,400,$blank
command "/tmp/t/a Del Snarf Redo | Look " "Edit 2,3>wc"
wait_for "Edit 2,3>wc prints nothing" has_pixels 1000,84,$tag 800,400,$body
command "/tmp/t/a Del Snarf Redo | Look " "Edit 2,3>wc>../n"
until_shell "has /tmp/n '2 2 4'" "Edit 2,3>wc has not read two lines"
shell "has a 'b c a' && echo they^' are as before'" "they are as before"
shell "kill acme | rc; echo pipers^' were killed'" "pipers were killed"
until_shell gone "a kill leaves a process"

start a
# Whether the rows of the second column from the first on have text, or not, as each argument says.
rows() {
    has_pixels || return 1
    y=104
    for wanted; do
        got=no
        od -An -v -tx1 -w3 -j $((header + (y * 1024 + 530) * 3)) -N 600 "$dir/shot.ppm" |
            grep -q "00 00 00" && got=yes
        [ $got = "$wanted" ] || return 1
        y=$((y + 20))
    done
}
clean="/tmp/t/a Del Snarf | Look "
command "$clean" "ls /tmp/t" first
wait_for "ls prints nothing" rows yes yes no
command "$clean" "grep -n . a /dev/null"
wait_for "grep prints nothing" rows yes yes yes yes yes no
[ -n "${KEEP_RUN:-}" ] && cp "$dir/shot.ppm" "$KEEP_RUN"

# Select the three lines, and sort them.
go 27 104
echo "mouse_button $left" >&3
go 27 158
echo "mouse_button 0" >&3
command "$clean" "|sort"
wait_for "|sort changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Undo Put" 74 Put
until_shell "has a 'a b c'" "the lines are not sorted"
run "/tmp/t/a Del Snarf Undo" 74 Undo
wait_for "Undo changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Redo Put" 74 Put
until_shell "has a 'b c a'" "one Undo leaves something of |sort"
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff"

# Undo has selected the lines.  Of two commands on them only the first replaces them, and what the
# other says goes to a window under that for messages.
command "/tmp/t/a Del Snarf Redo | Look " "|slow"
click $middle $((end_x + 5)) 84
wait_for "|slow changes nothing" has_pixels "16,84,$filled"
has_output() {
    has_pixels || return 1
    y=700
    while [ $y -gt 130 ]; do
        at=$((header + (y * 1024 + 990) * 3)) y=$((y - 10))
        [ "$(od -An -v -tx1 -j $at -N 3 "$dir/shot.ppm" | tr -d ' ')" = $tag ] && return 0
    done
    return 1
}
# Whether there is a second column with only one window.
lacks_output() { ! has_output && has_pixels 1000,84,$tag; }
wait_for "the output of the second |slow is nowhere" has_output
run "/tmp/t/a Del Snarf Undo Put" 74 Put
until_shell "has a 'b c a end'" "two commands on one selection do more than one"
run "/tmp/t/a Del Snarf Undo" 74 Undo
wait_for "Undo changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Redo Put" 74 Put
until_shell "has a 'b c a'" "one Undo leaves something of |slow"
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff"

# Undo has selected them again, and what takes their place is selected too.
shell "cp /n/disk/middle /tmp/m; echo it^' is near'" "it is near"
command "/tmp/t/a Del Snarf Redo | Look " "<cat /tmp/m"
wait_for "<cat changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Undo Put" 74 Put
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff"
command "/tmp/t/a Del Snarf Undo | Look " "|cat"
wait_for "|cat changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Undo Put" 74 Put
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff"
shell "fn sum { sed -n '1p; 1600p; \$p' \$1; cat \$1 | wc }; sum /tmp/m >/tmp/want; echo it^' is known'" "it is known"
until_shell "{sum a >/tmp/got; x=\`{cat /tmp/got}; has /tmp/want \$\"x}" "200 KB don't come through |cat"

# A command that prints without end: its name is in the first tag, keys work, and Kill.
command "/tmp/t/a Del Snarf Undo | Look " yes
wait_for "yes prints nothing" has_pixels "517,110,a4a060"
is_named() {
    has_pixels && od -An -v -tx1 -w3 -j $((header + (40 * 1024 + 196) * 3)) -N 90 "$dir/shot.ppm" |
        grep -q "00 00 00"
}
wait_for "the first tag doesn't say that yes runs" is_named
until_shell "{runs 'rc -c yes'}" "yes doesn't run"
go 200 600
type_keys q
wait_for "keys do nothing while yes runs" has_pixels "16,84,$filled"
run "Newcol Kill Exit" 30 Kill
until_shell "{! runs 'rc -c yes'}" "Kill leaves yes"
run "/tmp/t/a Del Snarf Undo Put" 74 Put
wait_for "Put leaves the text unsaved" has_pixels "16,84,ffffff"

# What a command leaves behind can be killed for as long as it writes.
command "/tmp/t/a Del Snarf Undo | Look " 'echo $% >/tmp/n'
until_shell "has /tmp/n /tmp/t/a" "\$% is not the name of the file"
command "/tmp/t/a Del Snarf Undo | Look " "many &"
until_shell "{runs '/bin/cat /n/disk/big'}" "many doesn't run"
wait_for "the first tag doesn't say that many is held" is_named
run "Newcol Kill Exit" 30 Kill
until_shell "{! runs '/bin/cat /n/disk/big'}" "Kill leaves what writes"
is_unnamed() { ! is_named; }
wait_for "the first tag says that many is held still" is_unnamed

# No command stays when acme ends by Exit or by a kill, and what was left behind and writes nothing
# doesn't keep the window.
command "/tmp/t/a Del Snarf Undo | Look " "sleep 1000 &"
until_shell "{runs '/bin/sleep 1000'}" "sleep doesn't run"
command "/tmp/t/a Del Snarf Undo | Look " "sleep 2000"
until_shell "{runs '/bin/sleep 2000'}" "sleep doesn't run"
run "Newcol Kill Exit" 30 Exit
until_shell "{gone && ! runs '/bin/sleep 2000'}" "Exit leaves a command"
wait_for "what a command left behind keeps the window" has_pixels 500,400,304050
shell "runs '/bin/sleep 1000' && kill sleep | rc; echo sleep^' was killed'" "sleep was killed"
start a
command "$clean" yes first
until_shell "{runs 'rc -c yes'}" "yes doesn't run"
shell "kill acme | rc; echo acme^' was killed'" "acme was killed"
until_shell "{gone && ! runs 'rc -c yes'}" "a kill leaves a command"

# Two windows on one text, the second under the text of the first.  Its box is as full as the other.
shell "echo one >a; echo a^' is short'" "a is short"
start a
twin=206
command "$clean" Zerox first
wait_for "Zerox opens no window" has_pixels "500,$twin,$tag" "16,$twin,ffffff" "16,84,ffffff"
go 200 600
type_keys x
wait_for "a key in one window is not in the other" has_pixels "16,84,$filled" "16,$twin,$filled"
command "/tmp/t/a Del Snarf Undo Put | Look " Putall
until_shell "has a xone" "Putall wrote nothing"
wait_for "Putall leaves a box full" has_pixels "16,84,ffffff" "16,$twin,ffffff" 800,400,$blank
go 200 600
type_keys y
wait_for "typing changes nothing" has_pixels "16,84,$filled" "16,$twin,$filled"
command "/tmp/t/a Del Snarf Undo Put | Look " "Dump ../state"
until_shell "{grep '^end' /tmp/state >/dev/null}" "Dump wrote nothing"
shell "has a xone && echo no^' file is saved'" "no file is saved"
run "Newcol Kill Exit" 30 Exit
wait_for "Exit says nothing" has_pixels 1000,84,$tag 800,400,$body
run "Newcol Kill Exit" 30 Exit
until_shell gone "Exit leaves a process"
wait_for "the window is still there" has_pixels 500,400,304050
echo "window -r 10 30 1000 700 acme -l /tmp/state &" >&4
wait_for "acme -l doesn't show both windows" \
    has_pixels "500,84,$tag" "16,84,$filled" "500,$twin,$tag" "16,$twin,$filled" 800,400,$blank
[ -z "${KEEP_LOAD:-}" ] || cp "$dir/shot.ppm" "$KEEP_LOAD"
# The text is as it was, and the file may be another by now, so Put asks once.
run "/tmp/t/a Del Snarf Put" 74 Put
wait_for "Put doesn't ask" has_pixels 1000,84,$tag 800,400,$body "16,84,$filled"
shell "has a xone && echo it^' was asked'" "it was asked"
run "/tmp/t/a Del Snarf Put" 74 Put
until_shell "has a xyone" "the text has not come back"
wait_for "Put leaves a box full" has_pixels "16,84,ffffff" "16,$twin,ffffff"
shell "kill acme | rc; echo loaders^' were killed'" "loaders were killed"
until_shell gone "a kill leaves a process"

# What isn't saved when the window is deleted, or a note ends acme, is in a new file in the home each
# time, and not in /tmp.  Without such a text there is none.
rescued="acme: what isn't saved is in /n/disk/usr/none/acme.dump."
shell "echo one >a; rm -f \$home/acme.dump*; ~ \$home /n/disk/usr/none && echo home^' is on the disk'" \
    "home is on the disk"
delete='for(w in /mnt/[0-9]*) {echo delete >$w/wctl &}'
start a
shell "$delete; echo a^' was deleted'" "a was deleted"
until_shell gone "a window that is deleted leaves a process"
shell "! ls \$home | grep acme.dump >/dev/null && echo nothing^' to save'" "nothing to save"
start a
go 200 600
type_keys q r
wait_for "typing changes nothing" has_pixels "16,84,$filled"
shell "$delete; echo q^' was deleted'" "q was deleted"
until_shell gone "a window that is deleted leaves a process"
wait_for "the console says nothing" grep -qaF "$rescued" "$dir/log"
shell "has a one && echo a^' is as it was'" "a is as it was"
wait_for "the window is still there" has_pixels 500,400,304050
echo "window -r 10 30 1000 700 acme -l &" >&4
wait_for "acme -l doesn't show the text" has_pixels "16,84,$filled"
go 200 300
go 200 200
type_keys v w
shell "sleep 1; kill acme | sed 's/ctl/note/' | rc; echo that^' was killed'" "that was killed"
until_shell gone "a kill leaves a process"
shell "count=\`{ls \$home | grep 'acme.dump\.' | wc -l}; ~ \$count 2 && echo both^' are kept'" "both are kept"
# The last is the newest by its number, whatever the times are, as some machines have no clock.
shell "sleep 1; touch \$home/acme.dump.1.*; grep -l vw \$home/acme.dump.2.* && echo the^' second has more'" \
    "the second has more"
wait_for "the window is still there" has_pixels 500,400,304050
echo "window -r 10 30 1000 700 acme -l &" >&4
wait_for "acme -l doesn't show the text" has_pixels "16,84,$filled"
shell "kill acme | sed 's/ctl/note/' | rc; echo it^' was killed'" "it was killed"
until_shell gone "a kill leaves a process"
shell "grep vw \$home/acme.dump.3.* >/dev/null && grep 'acme.dump.2.*: loaded' \$home/acme.dump.3.* >/dev/null && echo newest^' was loaded'" \
    "newest was loaded"

# Two that end at once lose neither's text, and acme -l says which of the two dumps it took.
shell "rm -f \$home/acme.dump*; echo two >b; echo home^' is empty'" "home is empty"
for name in a b; do
    wait_for "the window is still there" has_pixels 500,400,304050
    start $name
    go 200 500
    go 200 600
    type_keys $name $name z
    wait_for "typing changes nothing" has_pixels "16,84,$filled"
    [ $name = b ] || shell "for(w in /mnt/[0-9]*) echo hide >\$w/wctl; echo $name^' is hidden'" "$name is hidden"
done
shell "$delete; echo two^' were deleted'" "two were deleted"
until_shell gone "windows that are deleted leave a process"
shell "cat \$home/acme.dump.* >both; grep '^aazone' both >/dev/null && grep '^bbztwo' both >/dev/null && echo both^' texts are there'" \
    "both texts are there"
shell "! ls /tmp | grep acme.dump >/dev/null && echo none^' is in tmp'" "none is in tmp"
for name in a b; do
    shell "file=\`{grep -l '^$name$name' \$home/acme.dump.*}; echo found^' $name'" "found $name"
    wait_for "the window is still there" has_pixels 500,400,304050
    echo "window -r 10 30 1000 700 acme -l \$file &" >&4
    wait_for "acme -l doesn't show the text" has_pixels "500,84,$tag" "16,84,$filled" 800,400,$blank
    for time in 1 2; do
        run "/tmp/t/$name Del Snarf Put" 74 Put
        [ $time = 2 ] || wait_for "Put says nothing" has_pixels 800,400,$body
    done
    until_shell "grep '^$name$name' $name >/dev/null" "the text has not come back"
    shell "kill acme | rc; echo $name^' was killed'" "$name was killed"
    until_shell gone "a kill leaves a process"
done

# A script makes a window, has its events, does what the word Hello in its tag is for, and writes all
# others back, which are done then.  What it says to /dev/cons is in +Errors.
start a
command "$clean" "rc /n/disk/script" first
wait_for "the script makes no window" has_pixels 1000,84,$tag 800,400,$body
until_shell "{ls /tmp/id >/dev/null >[2]/dev/null}" "the script reads no events"
# Sweep button 2 over the word $2 in the tag of the second column that says $1.
sweep_right() {
    go $((528 + 10 * ${#1} + 2)) 84
    echo "mouse_button $middle" >&3
    go $((528 + 10 * (${#1} + ${#2}) + 3)) 84
    echo "mouse_button 0" >&3
}
sweep_right "/tmp/t/made Del Snarf Undo | Look " Hello
wait_for "an event does nothing" has_output
until_shell "{grep '^two\$' /tmp/seen >/dev/null >[2]/dev/null}" "the script changes nothing"
shell "grep '/tmp/t/made .*Hello' /tmp/index >/dev/null && grep '/tmp/t/.Errors' /tmp/index >/dev/null && echo index^' has both'" \
    "index has both"
shell "grep ' 6 *0 *0 /tmp/t/.Errors' /tmp/index >/dev/null && echo only^' again is there'" "only again is there"
sweep_right "/tmp/t/made " Del
until_shell "has /tmp/over over" "an event that is written back is not done"
command "$clean" "cat /dev/index >/tmp/index"
until_shell "{grep '/tmp/t/a ' /tmp/index >/dev/null >[2]/dev/null}" "the files are gone with the window"
shell "! grep /tmp/t/made /tmp/index >/dev/null && echo made^' is gone'" "made is gone"
shell "kill acme | rc; echo script^' was killed'" "script was killed"
until_shell gone "a kill leaves a process"

# Each of two has its own files.  When one ends, by Exit or a kill, what waits for an event there gets an
# error, whatever group it is in, and the other goes on.
shell "echo two >b; rm -f /tmp/left*; echo b^' is there'" "b is there"
start a
command "$clean" "rc /n/disk/left /tmp/left1" first
wait_for "cat makes no window" has_pixels 1000,84,$tag 800,400,$body
shell "runs '/bin/cat /dev/new/event' && echo cat^' waits'" "cat waits"
shell "for(w in /mnt/[0-9]*) echo hide >\$w/wctl; echo first^' is hidden'" "first is hidden"
wait_for "the window is still there" has_pixels 500,400,304050
start b
command "/tmp/t/b Del Snarf | Look " "cat /dev/index >/tmp/two" first
until_shell "{grep /tmp/t/b /tmp/two >/dev/null >[2]/dev/null}" "the second has no files"
shell "! grep /tmp/t/a /tmp/two >/dev/null && ! ls /tmp/left1 >[2]/dev/null && echo apart^' they are'" "apart they are"
command "/tmp/t/b Del Snarf | Look " "rc /n/disk/left /tmp/left2"
wait_for "cat makes no window" has_pixels 1000,84,$tag 800,400,$body
until_shell "{~ \`{{for(i in /proc/*/args) {cat \$i; echo}} >[2]/dev/null | grep '^/bin/cat /dev/new/event' | wc -l} 2}" \
    "cat doesn't wait in both"
run "Newcol Kill Exit" 30 Exit
until_shell "has /tmp/left2 over" "Exit leaves a read that waits"
wait_for "the window is still there" has_pixels 500,400,304050
shell "! ls /tmp/left1 >[2]/dev/null && echo other^' waits'" "other waits"
shell "kill acme | rc; echo first^' was killed'" "first was killed"
until_shell "has /tmp/left1 over" "a kill leaves a read that waits"
until_shell "{gone && ! runs '/bin/cat'}" "a kill leaves a process"

# An acme that a command of another starts has its own files in /dev too.
shell "rm -f /tmp/two; echo two^' is gone'" "two is gone"
start a
command "$clean" "rc /n/disk/nest" first
nested="$((26 + 10 * ${#clean} + 9)),75"
wait_for "no second acme is there" has_pixels 500,84,$tag $nested,$tag 800,400,$blank
command "/tmp/t/b Del Snarf | Look " "cat /dev/index /mnt/acme/index >/tmp/two" first
until_shell "{~ \`{grep /tmp/t/b /tmp/two >[2]/dev/null | wc -l} 2}" "the second has not its own files"
shell "! grep /tmp/t/a /tmp/two >/dev/null && echo none^' of the first'" "none of the first"
until_shell "{kill acme | rc >[2]/dev/null; gone}" "a kill leaves a process of two"
wait_for "the window is still there" has_pixels 500,400,304050

# A program ends the editor by an event.
start a
command "$clean" "rc /n/disk/leave" first
until_shell "{gone && ! runs '/bin/cat'}" "Exit as an event leaves a process"
wait_for "the window is still there" has_pixels 500,400,304050

# Without the process that takes requests acme says so, and runs commands all the same.  What waited
# gets an error, and a window whose events a program had is the user's again.
start a
command "$clean" "rc /n/disk/left /tmp/left3" first
wait_for "cat makes no window" has_pixels 1000,84,$tag 800,400,$body
shell "x=\`{ps | grep acme}; kill -x \$x(11); echo reader^' was killed'" "reader was killed"
until_shell "has /tmp/left3 over" "a read waits for files that are gone"
wait_for "nothing is said of the files" has_output
sweep_right " " Del
wait_for "Del does nothing in a window that a program had" lacks_output
command "$clean" "echo so >/tmp/so"
until_shell "has /tmp/so so" "a command needs the files"
[ -n "${KEEP_LOST:-}" ] && cp "$dir/shot.ppm" "$KEEP_LOST"
shell "kill acme | rc; echo last^' was killed'" "last was killed"
until_shell gone "a kill leaves a process"
grep -qi panic "$dir/log" && fail "panic"
echo "acme-check: ok"
