#!/usr/bin/env bash
# Step M23 (doc/TASK-LEAN-PARALLEL-501.md): the measurement behind doc/reports/REPORT-M23.md. Outside the build and CI.
#   scripts/m23/run.sh DIR    writes DIR/*.out, checks them and prints the counts. Seconds, after `lake build`.
# The systems come from fixed seeds, so all but the times is the same in each run. `python3 scripts/m23/summary.py DIR --freeze` writes
# derivations.tsv, and `lake env lean -j1 Replay.lean` in this directory then has Lean's kernel check each of its lines.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; out=$(cd "$1" && pwd)
(cd "$here" && lake build m23)
"$here/.lake/build/bin/m23" value "$here/../m15/residual.tsv" > "$out/value.out"
"$here/.lake/build/bin/m23" any "$here/../m17/outcomes.tsv" > "$out/any.out"
python3 "$here/summary.py" "$out"
