# The part of acme-check.sh, which reads this file, about the window that acme is in and the others.
# It passes when after a resize the picture is that of an acme which had the size from the start, and clicks and keys
# go to the new places.  A line that a shell's window shows is pasted in acme, and copied from there to
# the shell, which runs it.  A text that is too large for others to paste leaves them nothing.

# The sum of the pixels in the rectangle $1, $2, $3, $4 of the last screenshot.
sum_of() {
    y=$2
    while [ $y -lt $(($2 + $4)) ]; do
        tail -c +$((header + (y * 1024 + $1) * 3 + 1)) "$dir/shot.ppm" | head -c $(($3 * 3))
        y=$((y + 1))
    done | cksum
}
# Have acme's window be at $1, by the shell.
resize() {
    count=$((count + 1))
    shell "for(w in /mnt/[0-9]*) echo resize $1 >\$w/wctl; echo resized^' it' $count" "resized it $count"
}
# See whether the window looks as it did the last time, and have $picture be its sum.  A screenshot can
# have the upper part of a frame and the lower one of that before.
is_at_rest() {
    sleep 0.1
    has_pixels
    before=$picture
    picture=$(sum_of 10 30 "$1" "$2")
    [ "$picture" = "$before" ]
}
# Type two keys in the file, whose second row is at the height $3 then, so that both of acme's pictures were
# drawn, and have $picture be the sum of the window, which has the width $1 and the height $2.
picture_of() {
    # The caret shows that acme has the click.  A key could get there before a mere move.
    click $left 300 124
    wait_for "no caret at the end of the line" has_pixels 36,115,000000 36,132,000000 46,115,$body
    type_keys x
    wait_for "typing changes nothing" has_pixels "16,84,$filled" 46,$(($3 + 1)),000000 46,$(($3 + 18)),000000
    type_keys y
    wait_for "typing changes nothing" has_pixels 56,$(($3 + 1)),000000 56,$(($3 + 18)),000000
    picture=
    wait_for "the picture doesn't come to rest" is_at_rest "$1" "$2"
}
shell "cp /n/disk/c c; echo c^' is there'" "c is there"
wait_for "the window is still there" has_pixels 500,400,304050
echo "window -r 10 30 700 400 acme c &" >&4
wait_for "no small window" has_pixels 300,84,$tag "16,84,ffffff" 600,400,$blank 750,400,304050
picture_of 700 400 134
small=$picture
shell "kill acme | rc; echo small^' was killed'" "small was killed"
until_shell gone "a kill leaves a process"
wait_for "the window is still there" has_pixels 300,400,304050
start c
picture_of 1000 700 114
large=$picture
shell "kill acme | rc; echo large^' was killed'" "large was killed"
until_shell gone "a kill leaves a process"
wait_for "the window is still there" has_pixels 500,400,304050
# acme has nothing to draw when the size changes, and is told by the mouse alone.
start c
resize "10 30 700 400"
wait_for "acme doesn't take the smaller size" \
    has_pixels 300,84,$tag 400,84,$blank "16,84,ffffff" 600,400,$blank 750,400,304050
picture_of 700 400 134
[ "$picture" = "$small" ] || fail "a window made smaller has another picture"
resize "10 30 1000 700"
wait_for "acme doesn't take the larger size" has_pixels 500,84,$tag "16,84,$filled" 800,700,$blank
type_keys backspace backspace
wait_for "the keys go nowhere after a resize" has_pixels 36,115,000000 46,115,$body 56,115,$body
picture_of 1000 700 114
[ "$picture" = "$large" ] || fail "a window made larger has another picture"
run "/tmp/t/c Del Snarf Undo Put" 74 Put
until_shell "{grep '^2xy' c >/dev/null}" "Put is not where it is seen"
# Many sizes, one after another, end in the last.  One has no room for the second column, whose share
# of the width is another after that.
resize "10 30 300 200"
resize "200 100 60 40"
resize "200 100 14 100"
resize "200 100 8 8"
resize "10 30 1000 700"
wait_for "acme doesn't take the last of many sizes" \
    has_pixels 900,62,$tag 900,700,$blank 100,700,$body 1005,40,$tag
wait_for "the caret is not where it was" has_pixels 56,215,000000 56,232,000000
click $left 100 600
wait_for "the click goes nowhere after many sizes" has_pixels 56,215,$body 56,232,$body
type_keys z
wait_for "the keys go nowhere after many sizes" has_pixels 16,124,$filled
shell "kill acme | rc; echo resized^' was killed'" "resized was killed"
until_shell gone "a kill leaves a process"
wait_for "the window is still there" has_pixels 500,400,304050

# From a shell's window to acme, and back to the shell, by what the machine's own mouse selects.
shell "echo 'from the shell >/tmp/back' >/tmp/line; echo 'echo ' >a; echo lines^' are there'" "lines are there"
echo "window -r 10 570 1000 180 rc -c 'cat /tmp/line; exec rc' &" >&4
wait_for "no window for the shell" has_pixels 9,650,4080d0 500,700,000000
shell "for(w in /mnt/[0-9]*) if(grep '^10 570 ' \$w/wctl >/dev/null) win=\$w; echo shell^' is' \$win" "shell is /mnt/"
go 600 581
is_selected() {
    echo "mouse_button 1" >&3; echo "mouse_button 0" >&3
    echo "mouse_button 1" >&3; echo "mouse_button 0" >&3
    sleep 0.6
    has_pixels 20,571,305888
}
wait_for "the line is not selected" is_selected
shell "echo snarf >\$win/wctl; echo it^' is copied'" "it is copied"
until_shell "has \$win/snarf 'from the shell >/tmp/back'" "the shell's window copies nothing"
echo "window -r 10 30 1000 500 acme a &" >&4
wait_for "no window for a" has_pixels 500,84,$tag "16,84,ffffff" 800,400,$blank
columns="New Cut Paste Snarf Delcol"
# A release that comes to the machine with the next move would sweep, so that waits.
click $left 300 104
wait_for "no caret at the end of the line" has_pixels 76,95,000000 76,112,000000
sleep 0.3
run "$columns" 52 Paste
wait_for "Paste changes nothing" has_pixels "16,84,$filled"
run "/tmp/t/a Del Snarf Undo Put" 74 Put
until_shell "has a 'echo from the shell >/tmp/back'" "acme pastes something else"
go 27 104
echo "mouse_button $left" >&3
go 27 126
echo "mouse_button 0" >&3
wait_for "the line is not selected in acme" has_pixels "26,105,$selection" "500,105,$selection"
run "$columns" 52 Snarf
until_shell "has \$win/snarf 'echo from the shell >/tmp/back'" "Snarf gives the others nothing"
shell "echo current >\$win/wctl; echo paste >\$win/wctl; echo it^' is pasted'" "it is pasted"
until_shell "has /tmp/back 'from the shell'" "the shell doesn't run what acme copied"
shell "kill acme | rc; echo copiers^' were killed'" "copiers were killed"
until_shell gone "a kill leaves a process"

# 2 MB are too much for the others, who then get nothing, neither a part nor what was there before.
wait_for "the window is still there" has_pixels 500,400,304050
echo "window -r 10 30 1000 500 acme /n/disk/big &" >&4
wait_for "no window for the large file" has_pixels 500,84,$tag "16,84,ffffff" 800,400,$blank
command "/n/disk/big Del Snarf | Look " "Edit ," first
wait_for "Edit , selects nothing" has_pixels "26,105,$selection"
run "$columns" 52 Snarf
wait_for "nothing says that it is too large" has_pixels 1000,84,$tag 800,400,$body
until_shell "{! test -s \$win/snarf}" "the others get a part of a text"
shell "kill acme | rc; echo all^' is over'" "all is over"
until_shell gone "a kill leaves a process"
grep -qi panic "$dir/log" && fail "panic"
echo "acme-check: windows ok"
