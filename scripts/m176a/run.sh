#!/usr/bin/env bash
# Step M176A: `#logic_neg_confirm` before and after it reads written-out evidence directly. Outside the build and CI. PROTOCOL.md says what is claimed.
#   LAKE_ARTIFACT_CACHE=false scripts/m176a/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about an hour and a half.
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
turn() { M176_PUBLIC=1 M176_MODE=$1 M176_FILE="$out/$2.in" M176_OUT="$out/$2.txt" M176_RUNS=$3 lake env lean "${options[@]}" "$here/m176/Runs.lean"; }
turn public long 3
turn public short 3
turn limits limits 1
# What was over 100 ms slower in the counted run, again in processes of their own.
grep -E '^(exams-9|bakery-91|bakery-100)'$'\t' "$out/long.in" > "$out/again.in"
for run in 0 1 2; do turn called again 3; sed "s/^/$run\t/" "$out/again.txt"; done > "$out/again-all.txt"
# The same three and the smallest one, by the instructions of the whole process, which don't depend on the load of the machine.
export LEAN_PATH; LEAN_PATH=$(lake env printenv LEAN_PATH)
lean=$(lake env sh -c 'command -v lean')
for name in bakery-28 exams-9 bakery-91 bakery-100; do for way in before now; do
  count=$(M176_MODE=$way M176_NAME=$name M176_FILE="$out/long.in" valgrind --tool=callgrind --callgrind-out-file=/dev/null "$lean" "${options[@]}" "$here/m176/Runs.lean" 2>&1 | sed -n 's/.*Collected : //p')
  printf '%s\t%s\t%s\n' "$name" "$way" "$count"
done; done > "$out/instructions.txt"
python3 -B "$here/m176a/summary.py" --pack "$out" > "$here/m176a/recorded.txt"
