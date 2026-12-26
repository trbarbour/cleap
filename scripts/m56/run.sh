#!/usr/bin/env bash
# Step M56 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M56.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m56/run.sh DIR    after `lake build`. A minute. The output is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m56)
python3 -B "$here/scaling.py" write "$out"
for set in known fresh wide factor; do "$here/.lake/build/bin/m56" "$out/$set.in" plain scaled > "$out/$set.out"; done
"$here/.lake/build/bin/m56" "$out/large.in" scaled > "$out/large.out"
(cd "$here/../.." && lake env lean --run scripts/m56/queries.lean) > "$out/queries"
python3 -B "$here/scaling.py" compare "$out"
