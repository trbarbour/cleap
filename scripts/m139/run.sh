#!/usr/bin/env bash
# Step M139 (doc/TASK-LEAN-AFTER-1033.md): the runs behind doc/reports/REPORT-M139.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   [ONLY=chain] scripts/m139/run.sh DIR
# runs the 58 requests and prints the comparison. It exits with 1 if a claim fails. Use a machine that does nothing else. It takes about ten minutes.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/../.."
lake build Cleap.Bridge.M139Tests > /dev/null
status=0
M139_OUT="$out/runs.txt" lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m139/Runs.lean || status=$?
python3 -B scripts/m139/summary.py "$out/runs.txt" || status=$?
exit "$status"
