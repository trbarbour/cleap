#!/usr/bin/env bash
# Step M207: depth, a second check after a stop, and an editor. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m207/run.sh DIR [depth|after|editor...]
# 16 GB, and for `editor` a machine that does nothing else. It takes about an hour.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; } > "$out/Base.lean"
python3 -B "$here/m176/requests.py" held "$out/held.in"
for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
python3 -B "$here/m203/requests.py" large "$out/large.in"
python3 -B "$here/m203/requests.py" new "$out/made.in"
[ $# -gt 0 ] || set -- depth after editor
for part in "$@"; do case $part in
  depth)
    cat "$out/Base.lean" "$here/m207/Depth.lean" > "$out/Depth.lean"
    small=1,2,3,4,5,7,8,9,15,16,17,31,32,33,63,64,65
    # kind, sizes, part of the large requests
    kind() { M176_MODE=none M207_WHAT=$1 M207_SIZES=$2 M207_FILE="$out/large.in${3-}" M207_OUT="$out/depth-$1${3-}.txt" lake env lean "${options[@]}" "$out/Depth.lean"; }
    # Three at a time. Nothing here is a time.
    kind lines $small,255,256,257,1023,1024,1025 & kind rows $small,255,256,257,1023,1024,1025 &
    wait -n; kind chain $small,255,256,257 & wait -n; kind sum $small,255,256,257,1019,1020,1021 & wait -n; kind width $small,127,128,129 &
    for job in $(jobs -p); do wait "$job"; done
    split -n r/3 --numeric-suffixes -a 1 "$out/large.in" "$out/large.in"
    for i in 0 1 2; do kind file 0 $i & done
    for job in $(jobs -p); do wait "$job"; done
    cat "$out"/depth-file?.txt > "$out/depth-file.txt"
    for what in lines rows chain sum width file; do [ -s "$out/depth-$what.txt" ]; done;;
  after)
    cat "$out/Base.lean" "$here/m207/Fallback.lean" > "$out/Fallback.lean"
    { grep -hP '^(bakery-(28|45|70|91)|exams-(5|6|7|8)|dense-(8-5|12-35|20-45|32-25|64-5)|fill-(16-15|40-19|64-15|64-31|80-19))\t' "$out"/m159-*.in; cat "$out/made.in"; } > "$out/after.in"
    M176_MODE=none M207_FILE="$out/after.in" M207_OUT="$out/after.txt" lake env lean "${options[@]}" "$out/Fallback.lean";;
  editor)
    { grep -P '^(bakery-100|exams-10)\t' "$out/held.in"; grep -P '^exams-13\t' "$out/large.in"; } > "$out/editor.in"
    { cat "$out/Base.lean"; printf 'open M176Runs\n#m195_measured\n'; } > "$out/Text.lean"
    M176_MODE=none M195_MODE=text M195_FILE="$out/editor.in" M195_OUT="$out/editor.text" M195_RUNS=1 lake env lean "${options[@]}" "$out/Text.lean"
    M176_MODE=none python3 -B "$here/m207/editor.py" "$out/Base.lean" "$out/editor.in" "$out/editor.json" bakery-100 exams-10 exams-13 | cut -c1-300;;
  *) echo "no such part: $part" >&2; exit 1;;
esac; done
