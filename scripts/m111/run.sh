#!/usr/bin/env bash
# Step M111 (doc/TASK-LEAN-AFTER-928.md): the counts behind doc/reports/REPORT-M111.md. Outside the build and CI. PROTOCOL.md says what is counted.
#   scripts/m111/run.sh DIR
# About a minute, on a machine that does nothing else. Needs valgrind. It stops where a way gives another number, and where a count isn't proportional to the size.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here/../.."
lake build Cleap.Bridge.M111Share
lake env lean scripts/m111/Count.lean > "$out/count.tsv"
(cd "$here" && lake build)
python3 -B "$here/calls.py" "$out"
"$here/.lake/build/bin/m111" > "$out/times.tsv"
python3 -B "$here/summary.py" "$out"
