#!/usr/bin/env bash
# Step M52 (doc/TASK-LEAN-AFTER-654.md): the measurement behind doc/reports/REPORT-M52.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m52/run.sh DIR    after `lake build`. A few minutes. Everything but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m52)
python3 -B "$here/../m35/cases.py" "$out"
for set in known fresh unit sparse difference; do "$here/.lake/build/bin/m52" replies "$out/$set.in" 200 > "$out/$set.out"; done
python3 -B "$here/compare.py" "$out" 200
for set in known fresh unit sparse difference; do echo "times $set"; "$here/.lake/build/bin/m52" times "$out/$set.in" 200 5 | tee "$out/$set.times"; done
