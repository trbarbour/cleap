#!/usr/bin/env bash
# Step M49 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M49.md. Outside the build and CI.
#   scripts/m49/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts, after `lake build`, on a machine that does nothing else. The
# systems come from fixed seeds, so all but the times is the same in each run. PROTOCOL.md says what is compared.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m49)
for step in m30 m34 m40; do python3 -B "$here/../$step/cases.py" "$out"; done
m49=$here/.lake/build/bin/m49
"$m49" ways > "$out/ways"
for set in known permuted neighbours fresh wide new small coupled wider far; do
  "$m49" replay "$out/$set.in" > "$out/$set.replay"
  "$m49" time "$out/$set.in" 7 > "$out/$set.time"
done
# the numbers that step M40 has from Z3, with the guards of their requests
awk -F'\t' -v OFS='\t' 'FNR == NR { if ($8 == "z3") y[$1 FS $2] = $9; next } ($1 FS $2) in y { print $0, y[$1 FS $2] }' \
  "$here/../m40/recovered.tsv" "$out"/{known,permuted,neighbours,fresh,wide,new,small,coupled,wider}.in > "$out/supplied.in"
"$m49" supplied "$out/supplied.in" > "$out/supplied"
python3 -B "$here/summary.py" "$out"
