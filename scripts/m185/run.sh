#!/usr/bin/env bash
# Step M185 (doc/TASK-LEAN-AFTER-1379.md): the runs behind doc/reports/REPORT-M185.md. Outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m185/run.sh
# It writes edges.tsv and editor.json beside itself. Use a machine that does nothing else. It takes a few minutes.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Cleap.Bridge.M176Read > /dev/null
lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m185/Edges.lean > scripts/m185/edges.tsv
lake env lean -Dbackward.match.sparseCases=false -DautoImplicit=false scripts/m185/Notation.lean # nothing to say
python3 -B scripts/m185/editor.py scripts/m185/editor.json
