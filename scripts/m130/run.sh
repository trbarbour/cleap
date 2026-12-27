#!/usr/bin/env bash
# Step M130 (doc/TASK-LEAN-AFTER-1017.md): the measurement behind doc/reports/REPORT-M130.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m130/run.sh DIR    after `lake build`. There are no times: everything is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m130 search130)
for size in "1 1 12" "1 2 20" "1 3 10" "1 4 10" "2 1 8" "2 2 10" "2 3 9"; do "$here/.lake/build/bin/search130" $size; done > "$out/small.txt"
cat "$out/small.txt"
python3 -B "$here/cases.py" "$out"
for set in near near2 coupled small crowded later; do "$here/.lake/build/bin/m130" "$out/$set.in" > "$out/$set.out"; done
python3 -B "$here/seeds.py" "$out"
