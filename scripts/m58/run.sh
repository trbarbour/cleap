#!/usr/bin/env bash
# Step M58 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M58.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m58/run.sh DIR [training]
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
kind=${2:-unseen}
(cd "$here" && lake build m58)
python3 -B "$here/cases.py" "$out" "$kind"
m58=$here/.lake/build/bin/m58
ways="m51.0 pairs.300 all-4.300 all-9.300 picked-8.300 picked-16.300 pairs.100 all-4.100 all-9.100 picked-8.100 picked-16.100"
for set in coupled coupled5 wider crowded threeway; do
  for k in 1 2 3; do
    order=$ways
    [ $k = 2 ] && order=$(tr ' ' '\n' <<< "$ways" | tac)
    for way in $order; do "$m58" "$out/$kind-$set.in" "${way%.*}" "${way#*.}" > "$out/$kind-$set.$way.$k"; done
  done
done
python3 -B "$here/summary.py" "$out" "$kind" | tee "$out/$kind.txt" # recorded.txt is the one of `unseen` behind the report
