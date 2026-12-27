#!/usr/bin/env bash
# Step M135, second part: the measurement behind doc/reports/REPORT-M135B.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m135b/run.sh DIR [SEED]
# needs `lake build` first and an idle machine. Everything runs one after another.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
lake build
python3 -B ../m135/asked.py "$out" "${2:-1351}" 24
python3 -B queries.py "$out"
python3 -B hours.py > "$out/weeks.lean"
for f in "$out"/ask-*.lean "$out/weeks.lean"; do
  [ -s "${f%.lean}.done" ] && continue  # a run that was stopped goes on
  lake env lean -Dbackward.match.sparseCases=false "$f" > "${f%.lean}.out"
  date > "${f%.lean}.done"
done
python3 -B summary.py "$out"
