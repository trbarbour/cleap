#!/usr/bin/env bash
# Step M176 (doc/TASK-LEAN-AFTER-1314.md): the runs behind doc/reports/REPORT-M176.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   LAKE_ARTIFACT_CACHE=false scripts/m176/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about an hour and a half.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../m121"
lake build m121 KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
for set in held limits; do python3 -B "$here/requests.py" $set "$out/$set.in"; done
for set in first held again; do python3 -B "$here/../m159/made.py" $set "$out/m159-$set.in"; done
grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9))'$'\t' "$out"/m159-*.in > "$out/known.in"
python3 -B "$here/../m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
grep -hE '^(bakery-91|exams-9|dense-90-95)'$'\t' "$out"/{held,known}.in > "$out/memory.in"
turn() { M176_MODE=$1 M176_FILE="$out/$2.in" M176_OUT="$out/$2.txt" M176_RUNS=$3 lake env lean "${options[@]}" "$here/Runs.lean"; }
turn all held 5
turn all known 5
turn whole short 3
turn limits limits 1
# What was over 100 ms slower in the counted run, again in processes of their own
grep -hE '^(bakery-(45|80)|exams-10|dense-90-8)'$'\t' "$out"/{held,known}.in > "$out/again.in"
for run in 0 1 2; do turn let again 3; sed "s/^/$run\t/" "$out/again.txt"; done > "$out/again-all.txt"
turn look again 5 && mv "$out/again.txt" "$out/look.txt"
: > "$out/memory.txt"
for run in 0 1 2; do for name in bakery-91 exams-9 dense-90-95; do for way in load today written sparse; do
  peak=$(M176_MODE=$way M176_NAME=$name M176_FILE="$out/memory.in" python3 -B "$here/../m150/peak.py" lake env lean "${options[@]}" "$here/Runs.lean")
  printf '%s\t%s\t%s\t%s\n' "$name" "$way" "$run" "$peak" >> "$out/memory.txt"
done; done; done
python3 -B "$here/summary.py" --pack "$out" > "$here/recorded.txt"
