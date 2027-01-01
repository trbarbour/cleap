#!/usr/bin/env bash
# Step M215: the boundary of the mixed check. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m215/run.sh DIR [command|check|wrong|switch|beats|days]...
# 16 GB, and a machine that does nothing else.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd); shift
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; cat "$here/m207/Depth.lean" "$here/m215/Boundary.lean"; } > "$out/Boundary.lean"
if [ ! -f "$out/days.in" ]; then
  python3 -B "$here/m176/requests.py" held "$out/held.in"
  for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
  python3 -B "$here/m203/requests.py" large "$out/large.in"
  python3 -B "$here/m203/requests.py" new "$out/made.in"
  { grep -P '^bakery-300\t' "$out/large.in"; grep -hP '^(bakery-100|exams-10)\t' "$out/held.in"; grep -hP '^bakery-110\t' "$out/made.in"; grep -hP '^exams-7\t' "$out"/m159-*.in; } > "$out/command.in"
  cp "$out/command.in" "$out/check.in"; cp "$out/command.in" "$out/wrong.in"
  # Step M207's 24, and 300 days.
  { grep -hP '^(bakery-(28|45|70|91)|exams-(5|6|7|8)|dense-(8-5|12-35|20-45|32-25|64-5)|fill-(16-15|40-19|64-15|64-31|80-19))\t' "$out"/m159-*.in; cat "$out/made.in"; grep -P '^bakery-300\t' "$out/large.in"; } > "$out/beats.in"
  python3 -B "$here/m215/days.py" "$out/days.in"
fi
[ $# -gt 0 ] || set -- command check wrong switch beats days
for mode in "$@"; do
  file="$out/$mode.in"; [ "$mode" != switch ] || unset file
  env ${file:+M215_FILE="$file"} M176_MODE=none M215_MODE="$mode" M215_RUNS="${M215_RUNS:-8}" M215_OUT="$out/$mode.part" lake env lean "${options[@]}" "$out/Boundary.lean"
  mv "$out/$mode.part" "$out/$mode.txt"
done
