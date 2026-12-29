#!/usr/bin/env bash
# Step M176A: `#logic_neg_confirm` before and after it reads written-out evidence directly. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m176a/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about two hours and a half.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M116Tests > /dev/null
# The answers where checks stop. Only the command differs, and its name in the messages.
sed 's/#logic_neg_confirm/#m176_before/; 1i import Cleap.Bridge.M159Confirm' "$here/m139a/Runs.lean" > "$out/before.lean"
sed '1i import Cleap.Bridge.M159Confirm' "$here/m139a/Runs.lean" > "$out/now.lean"
for side in before now; do
  cp "$out/$side.lean" "$out/Runs.lean" # one name, so the constants have the same names
  lake env lean "${options[@]}" "$out/Runs.lean" | sed 's/#m176_before/#logic_neg_confirm/g' | cut -f1,2,4,5 > "$out/$side.stops"
done
cmp "$out/before.stops" "$out/now.stops"
for set in held limits; do python3 -B "$here/m176/requests.py" $set "$out/$set.in"; done
for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
{ grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9))'$'\t' "$out"/m159-*.in; grep -E '^(bakery-100|exams-10|dense-28-8|dense-56-40|dense-90-95|fill-26-25)'$'\t' "$out/held.in"; } > "$out/long.in"
python3 -B "$here/m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
turn() { M176_PUBLIC=1 M176_MODE=$1 M176_FILE="$out/$2.in" M176_OUT="$out/$2.txt${4:-}" M176_RUNS=$3 lake env lean "${options[@]}" "$here/m176/Runs.lean"; }
turn public long 3
turn public short 3
turn limits limits 1
# The long ones in eight pairs, in two processes. The way that comes first alternates.
for run in 0 1; do turn paired long 4 .paired; sed "s/^/$run\t/" "$out/long.txt.paired"; done > "$out/paired.txt"
# What was left to Lean and looked slower in the recorded run's pairs, in 20 more.
grep -E '^(exams-7|bakery-91|dense-90-95)'$'\t' "$out/long.in" > "$out/more.in"
turn called more 20
# Some of them by the instructions of the whole process, which don't depend on the load of the machine. Each takes up to a quarter of an hour, so three at a time.
export LEAN_PATH; LEAN_PATH=$(lake env printenv LEAN_PATH)
lean=$(lake env sh -c 'command -v lean')
count() {
  local n
  n=$(M176_MODE=$2 M176_NAME=$1 M176_FILE="$out/long.in" valgrind --tool=callgrind --callgrind-out-file=/dev/null "$lean" "${options[@]}" "$here/m176/Runs.lean" 2>&1 | sed -n 's/.*Collected : //p')
  printf '%s\t%s\t%s\n' "$1" "$2" "$n" > "$out/count-$1-$2.txt"
}
for name in bakery-28 exams-9 bakery-91 bakery-100 dense-90-95; do for way in before now; do
  while [ "$(jobs -rp | wc -l)" -ge 3 ]; do wait -n; done
  count "$name" "$way" &
done; done
wait
cat "$out"/count-*.txt > "$out/instructions.txt"
python3 -B "$here/m176a/summary.py" --pack "$out" > "$here/m176a/recorded.txt"
