#!/usr/bin/env bash
# Step M195 (doc/TASK-LEAN-AFTER-1440.md): the runs behind doc/reports/REPORT-M195.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   LAKE_ARTIFACT_CACHE=false scripts/m195/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about two hours.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
here=$(cd "$(dirname "$0")/.." && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
cd "$here/m121"
lake build m121 KicsLean/Cleap.Bridge.M176Read KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long KicsLean/Cleap.Bridge.M116Tests > /dev/null
{ sed '$d' "$here/m176/Runs.lean"; cat "$here/m195/Split.lean"; } > "$out/Runs.lean"
# Step M176A's 13 long requests, made as its run.sh makes them, and new ones.
python3 -B "$here/m176/requests.py" held "$out/held.in"
for set in first held again; do python3 -B "$here/m159/made.py" $set "$out/m159-$set.in"; done
{ grep -hE '^(bakery-(28|45|70|91)|exams-(5|7|9))'$'\t' "$out"/m159-*.in; grep -E '^(bakery-100|exams-10|dense-28-8|dense-56-40|dense-90-95|fill-26-25)'$'\t' "$out/held.in"; } > "$out/long.in"
python3 -B "$here/m195/requests.py" "$out/new.in"
turn() { M195_MODE=$1 M195_FILE="$out/$2.in" M195_OUT="$out/$3" M195_RUNS=$4 lake env lean "${options[@]}" "$out/Runs.lean"; }
turn cohort long cohort-0.txt 6
turn cohort long cohort-1.txt 6
turn cohort new new-cohort.txt 6
turn look long look.txt 20
turn look new new-look.txt 20
turn parts long parts.txt 6
turn parts new new-parts.txt 6
# The two requests whose check was slower for the reader's term in the recorded run: the allocations of the check.
{ grep '^exams-10'$'\t' "$out/long.in"; grep '^bakery-95'$'\t' "$out/new.in"; } > "$out/more.in"
turn parts more more.txt 2
grep 'check, heartbeats' "$out/more.txt" > "$out/beats.txt"
turn text long long.text 1
python3 -B "$here/m195/editor.py" "$out/Runs.lean" "$out/long.in" "$out/editor.json" bakery-28 bakery-100 exams-9 dense-90-95 | cut -c1-300
python3 -B "$here/m195/summary.py" --pack "$out" > "$here/m195/recorded.txt"
