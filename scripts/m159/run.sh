#!/usr/bin/env bash
# Step M159 (doc/TASK-LEAN-AFTER-1201.md): the runs behind doc/reports/REPORT-M159.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   LAKE_ARTIFACT_CACHE=false scripts/m159/run.sh DIR
# Use a machine that does nothing else. It takes about forty minutes.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../m121"
lake build m121 KicsLean/Cleap.Bridge.M159Confirm KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
for set in first held again; do python3 -B "$here/made.py" $set "$out/$set.in"; done
python3 -B "$here/../m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
turn() { M159_MODE=$1 M159_FILE="$out/$2.in" M159_OUT="$out/$3" lake env lean "${options[@]}" "$here/Runs.lean"; }
turn seen short seen.txt
[ -s "$out/short.txt" ] || turn short short short.txt
turn all first first.txt
turn all held held.txt
turn all again again.txt
cat "$out"/{first,held,again}.in | grep -E '^(exams-7|exams-8|bakery-50|bakery-70|bakery-77)\b' > "$out/early.in"
turn early early early.txt
cat "$out/first.in" "$out/held.in" "$out/again.in" > "$out/long.in"
# These two measure no time, so they share the machine.
turn usual long usual.tsv & usual=$!
: > "$out/memory.tsv"
for name in bakery-91 exams-8 dense-80-100; do
  for _ in 1 2 3; do
    for way in load today packed picked; do
      kib=$(M159_MODE=$way M159_NAME=$name M159_FILE="$out/held.in" lake env python3 -B "$here/../m150/peak.py" lean "${options[@]}" "$here/Runs.lean")
      printf '%s\t%s\t%s\n' "$name" "$way" "$kib" >> "$out/memory.tsv"
    done
  done
done
wait "$usual"
python3 -B "$here/summary.py" --pack "$out" > "$here/recorded.txt"
