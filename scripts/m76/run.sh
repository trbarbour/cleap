#!/usr/bin/env bash
# Step M76 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M76.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m76/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m76) > "$out/build.txt" 2>&1 || { tail -30 "$out/build.txt" >&2; exit 1; }
python3 -B "$here/cases.py" "$out"
m76=$here/.lake/build/bin/m76
ways=(old m57-64 m76-64 m57-128 m76-128)
# Not timed, so several at once.
for way in "${ways[@]}" sizes; do echo "$way"; done |
  xargs -P 4 -I{} sh -c '"$1" "$2/thousands.in" "$3" > "$2/thousands.$3.1"' _ "$m76" "$out" {}
for set in m33 m45 scaled constants; do "$m76" "$out/$set.in" sizes > "$out/$set.sizes.1"; done
for digits in 64 128; do "$m76" "$out/long.in" corner "$digits" > "$out/long.$digits"; done
for k in 1 2 3 4 5; do
  order=("${ways[@]}")
  [ $((k % 2)) = 0 ] && order=(m76-128 m57-128 m76-64 m57-64 old)
  for set in m33 m45 scaled constants; do
    for way in "${order[@]}"; do "$m76" "$out/$set.in" "$way" > "$out/$set.$way.$k"; done
  done
done
python3 -B "$here/summary.py" "$out"
