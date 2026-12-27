#!/usr/bin/env bash
# Step M127 (doc/TASK-LEAN-AFTER-1017.md): the runs behind doc/reports/REPORT-M127.md. Outside the build and CI. PROTOCOL.md says what is claimed.
#   scripts/m127/run.sh DIR
# interrupts four commands with the boundary and without it, and shows what Lean writes to a module's file after an interruption. Use a machine that does nothing else. It takes about two minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here/../.."
lake build Cleap.Bridge.M127Tests Cleap.Bridge.AddRefRec Cleap.Bridge.M19Confirm > /dev/null
root=$(pwd)
status=0
lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m127/Runs.lean > "$out/runs.txt" || status=$?
grep -P '^(time|cost|run|sum)\t|error' "$out/runs.txt"
for file in Token Leak; do
  # Lean takes a module's name from its path, so it runs beside the file.
  (cd "$here" && lake --dir="$root" env lean -o "$out/$file.olean" "$file.lean")
  echo "$file.lean: exit 0"
  M127_OLEAN="$out/$file.olean" lake env lean scripts/m127/Look.lean
done
exit "$status"
