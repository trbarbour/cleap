#!/usr/bin/env bash
# Step M116 (doc/TASK-LEAN-AFTER-976.md): the runs behind doc/reports/REPORT-M116.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m116/run.sh OUT
# writes the lines of the runs to OUT and prints the comparison. Use a machine that does nothing else. It takes about 10 minutes.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
out=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cd "$root"
lake build Cleap.Bridge.M116Tests > /dev/null
lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m116/Runs.lean > "$out"
python3 -B scripts/m116/summary.py "$out"
