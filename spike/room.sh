# Have the temporary files of a check in target/check, and end it at once if there is no room.
# usage: . spike/room.sh   (in the root of the tree)
# /tmp can be in memory, and shared.  A quota is not seen in what `df` says, so 100 MB are written.
TMPDIR=$PWD/target/check
export TMPDIR
# macOS's own ignores TMPDIR when it is given no template.
mktemp() { command mktemp "$@" "$TMPDIR/tmp.XXXXXX"; }
probe=
trap 'rm -f "$probe"; exit 1' HUP INT TERM
if ! mkdir -p "$TMPDIR" || ! probe=$(mktemp) ||
    ! dd if=/dev/zero of="$probe" bs=1048576 count=100 2>/dev/null; then
    echo "${0##*/}: no room for 100 MB in $TMPDIR" >&2
    rm -f "$probe"
    exit 1
fi
rm -f "$probe"
trap - HUP INT TERM
