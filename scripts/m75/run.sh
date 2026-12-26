#!/usr/bin/env bash
# Step M75 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M75.md. Outside the build and CI.
#   scripts/m75/run.sh DIR
# writes the requests DIR/*.in and the runs, and prints the counts, after `lake build`. The systems come from fixed seeds, so all but the times is the same in
# each run. PROTOCOL.md says what is compared. About 15 minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
mkdir -p "$here/.lake"
(cd "$here" && leanc -c count.c -o .lake/count.o && lake build m75 m75count) > "$out/build.txt" 2>&1 || { tail -30 "$out/build.txt" >&2; exit 1; }
for step in m30 m34 m41 m51 m75; do python3 -B "$here/../$step/cases.py" "$out"; done > "$out/cases.txt"
bin=$here/.lake/build/bin
ways=(original once named first m41)
python3 -B "$here/emitted.py" "$here/../.." > "$out/emitted.txt"
for set in old held; do
  for way in "${ways[@]}"; do "$bin/m75count" "$out/$set.in" "$way" > "$out/$set.$way.count" & done
  wait
done
for way in original once named; do
  for limits in "1 2000 60 1000" "8 30 60 1000" "8 2000 10 1000" "8 2000 60 10"; do
    # shellcheck disable=SC2086
    "$bin/m75count" "$out/held.in" "$way" $limits > "$out/held-${limits// /-}.$way.count"
  done
done
# The times: nothing else runs now.
for k in 1 2 3 4 5; do
  order=("${ways[@]}")
  [ $((k % 2)) = 0 ] && order=(m41 first named once original)
  for set in old held; do
    for way in "${order[@]}"; do "$bin/m75" "$out/$set.in" "$way" > "$out/$set.$way.$k"; done
  done
done
python3 -B "$here/summary.py" "$out"
