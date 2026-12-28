#!/usr/bin/env bash
# Step M166 (doc/TASK-LEAN-AFTER-1258.md): the runs behind doc/reports/REPORT-M166.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   LAKE_ARTIFACT_CACHE=false scripts/m166/run.sh DIR
# Use a machine that does nothing else, with 16 GB. It takes about two hours.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../m121"
lake build m121 KicsLean/Cleap.Bridge.M166Guards KicsLean/Cleap.Bridge.M121Client KicsLean/Cleap.Bridge.M121Long > /dev/null
for set in first held again; do python3 -B "$here/../m159/made.py" $set "$out/$set.in"; done
cat "$out"/{first,held,again}.in > "$out/m159.in"
python3 -B "$here/../m141/short.py" "$out/every.in"
awk 'NR % 3 == 0 && NR % 20 != 1' "$out/every.in" > "$out/short.in"
pick() { grep -E "^($1)"$'\t' "$out/m159.in"; }
pick 'bakery-(28|45|70|91)|exams-(5|7|9)|dense-(24-10|48-100|80-35|72-90|64-50)' > "$out/long.in"
pick 'bakery-45|exams-6|dense-24-35' > "$out/refs.in"
pick 'bakery-91|exams-9|dense-80-35' > "$out/memory.in"
turn() { M166_MODE=$1 M166_FILE="$out/$2.in" M166_OUT="$out/$2.txt" M166_RUNS=$3 lake env lean "${options[@]}" "$here/Runs.lean"; }
turn all long 5
turn short short 3
turn refs refs 5
: > "$out/memory.txt"
for run in 0 1 2; do for name in bakery-91 exams-9 dense-80-35; do for way in load today picked rows; do
  peak=$(M166_MODE=$way M166_NAME=$name M166_FILE="$out/memory.in" python3 -B "$here/../m150/peak.py" lake env lean "${options[@]}" "$here/Runs.lean")
  printf '%s\t%s\t%s\t%s\n' "$name" "$way" "$run" "$peak" >> "$out/memory.txt"
done; done; done
# Added after the dense controls (PROTOCOL.md, "Without the rule").
pick '(dense|fill)-.*' > "$out/dense.in"
cp "$out/short.in" "$out/always.in"
turn always dense 5
turn always always 3
pick 'bakery-(10|28)|exams-5|dense-(6-100|16-100|12-100|24-35|48-100)|fill-32-15' > "$out/depth.in"
turn depth depth 1
python3 -B "$here/summary.py" --pack "$out" > "$here/recorded.txt"
