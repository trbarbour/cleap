#!/usr/bin/env bash
# Step M203 (doc/TASK-LEAN-AFTER-1508.md): the runs behind doc/reports/REPORT-M203.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   LAKE_ARTIFACT_CACHE=false scripts/m203/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about an hour and a half.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M203Pieces KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M116Tests > /dev/null
{ sed '$d' "$here/m176/Runs.lean" | sed 's/^import Measure$/&\nimport Cleap.Bridge.M203Pieces/'; sed '$d' "$here/m195/Split.lean" | sed '$d'; cat "$here/m203/Pieces.lean"; } > "$out/Runs.lean"
# Step M195's 13 long requests, made as its run.sh makes them; new ones; large ones; and a third of step M141's short ones, as step M176 chose them.
python3 -B "$here/m176/requests.py" held "$out/held.in"
for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
{ grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9))'$'\t' "$out"/m159-*.in; grep -E '^(bakery-100|exams-10|dense-28-8|dense-56-40|dense-90-95|fill-26-25)'$'\t' "$out/held.in"; } > "$out/long.in"
{ python3 -B "$here/m203/requests.py" new "$out/made.in"; cat "$out/made.in"; grep -hE '^exams-(6|8)'$'\t' "$out"/m159-*.in; } > "$out/new.in"
python3 -B "$here/m203/requests.py" large "$out/large.in"
python3 -B "$here/m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
turn() { M203_MODE=$1 M203_FILE="$out/$2.in" M203_OUT="$out/$1-$2.txt" M203_RUNS=$3 lake env lean "${options[@]}" "$out/Runs.lean"; }
turn whole long 6
turn whole new 6
turn parts long 4
turn parts new 4
turn whole short 3
turn wrong long 2
turn wrong new 2
turn limits large 1
for set in long new short; do turn parse $set 6; done
: > "$out/memory.txt"
for run in 0 1 2; do for name in bakery-100 exams-10 dense-90-95; do for way in load today split one pieces; do
  peak=$(M203_MODE=memory M203_WAY=$way M203_NAME=$name M203_FILE="$out/long.in" python3 -B "$here/m150/peak.py" lake env lean "${options[@]}" "$out/Runs.lean")
  printf '%s\t%s\t%s\t%s\n' "$name" "$way" "$run" "$peak" >> "$out/memory.txt"
done; done; done
# What a client pays to import the theory.
echo 'import Cleap.Bridge.M19Confirm' > "$out/without.lean"
printf 'import Cleap.Bridge.M19Confirm\nimport Cleap.Bridge.M203Fast\n' > "$out/with.lean"
: > "$out/imports.txt"
for run in 0 1 2 3 4 5 6 7 8 9; do for way in without with; do
  start=$(date +%s%N); lake env lean "$out/$way.lean"; printf '%s\t%s\t%s\n' "$way" "$run" "$((($(date +%s%N) - start) / 1000))" >> "$out/imports.txt"
done; done
{ sed '$d' "$out/Runs.lean" | sed '$d'; printf 'open M176Runs\n#m195_measured\n'; } > "$out/Text.lean"
M195_MODE=text M195_FILE="$out/long.in" M195_OUT="$out/long.text" M195_RUNS=1 lake env lean "${options[@]}" "$out/Text.lean"
python3 -B "$here/m203/hovers.py" "$out/Runs.lean" "$out/long.in" "$out/editor.json" bakery-100 exams-9 | cut -c1-300
python3 -B "$here/m203/summary.py" --pack "$out" > "$here/m203/recorded.txt"
