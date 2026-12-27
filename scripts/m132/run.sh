#!/usr/bin/env bash
# Step M132 (doc/TASK-LEAN-AFTER-1017.md): the runs behind doc/reports/REPORT-M132.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m132/run.sh DIR
# repeats one check as machine code and interpreted, then runs the 46 requests and prints the comparison. It exits with 1 if a claim fails. Use a machine that does nothing else. It takes about half an hour.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/../.."
lake build Cleap.Bridge.M132Tests Cleap.Bridge.M132Fresh > /dev/null
lake env lean --run scripts/m132/Native.lean interpreted
lake env lean -c "$out/Native.c" scripts/m132/Native.lean
lake env leanc -O3 -o "$out/native" "$out/Native.c" .lake/build/ir/Cleap/Bridge/M132Fresh.c
lake env "$out/native" machine code
status=0
M132_OUT="$out/runs.txt" lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m132/Runs.lean || status=$?
python3 -B scripts/m132/summary.py "$out/runs.txt" || status=$?
exit "$status"
