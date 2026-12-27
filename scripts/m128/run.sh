#!/usr/bin/env bash
# Step M128 (doc/TASK-LEAN-AFTER-1017.md): the runs behind doc/reports/REPORT-M128.md. Outside the build and CI. PROTOCOL.md says what is claimed.
#   scripts/m128/run.sh DIR
# makes 112 checks by the command's route and by the adapter, and shows how the kernel counts heartbeats. It exits with 1 if the claim fails. Use a machine that does nothing else. It takes about half a minute.
set -euo pipefail
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$(dirname "$0")/../.."
lake build Cleap.Bridge.M128Typed Cleap.Bridge.M98Client Cleap.Bridge.E8Rollback > /dev/null
status=0
lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m128/Runs.lean > "$out/runs.txt" || status=$?
grep -P '^sum\t|error' "$out/runs.txt"
lake env lean scripts/m128/Beats.lean
exit "$status"
