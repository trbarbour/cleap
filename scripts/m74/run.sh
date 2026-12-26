#!/usr/bin/env bash
# Step M74 (doc/TASK-LEAN-AFTER-754.md): the comparison behind doc/reports/REPORT-M74.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m74/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about ten minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
export LEAN_PATH=$(lake env printenv LEAN_PATH)
lean -Dbackward.match.sparseCases=false Check.lean
python3 -B measure.py "$out"
python3 -B summary.py "$out"
