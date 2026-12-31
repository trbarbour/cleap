#!/usr/bin/env bash
# Step M203: the second run, after `grow` was repaired. DIR is the directory of run.sh, whose inputs it takes.
#   LAKE_ARTIFACT_CACHE=false scripts/m203/again.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about 50 minutes.
set -euo pipefail
out=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M116Tests > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; cat "$here/m203/Pieces.lean"; } > "$out/Again.lean"
turn() { M203_WAYS=today,again,one,pieces M203_MODE=$1 M203_FILE="$out/$2.in" M203_OUT="$out/repaired-$1-$2.txt" M203_RUNS=$3 lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false "$out/Again.lean"; }
turn limits large 1
turn whole long 6
turn whole new 6
turn whole short 3
turn wrong long 2
turn wrong new 2
python3 -B "$here/m203/summary.py" --pack-repaired "$out" > "$here/m203/recorded.txt"
