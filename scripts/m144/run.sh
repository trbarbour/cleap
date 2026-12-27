#!/usr/bin/env bash
# Step M144: the measurement behind doc/reports/REPORT-M144.md, outside the build and CI. PROTOCOL.md says what is measured.
#   scripts/m144/run.sh DIR
# needs `lake build Cleap.Bridge.M144Stops Cleap.Bridge.LU1Client` first and an idle machine. One request after another. A run that was stopped goes on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1/old" "$1/held" && cd "$1" && pwd)
cd "$here"
lake build
python3 -B ../m135/asked.py "$out/old" 1351 24
python3 -B ../m135/asked.py "$out/held" 1441 24
python3 -B files.py "$out/old" "$out/held" "$out"
for f in "$out"/ask-*.lean "$out/weeks.lean"; do
  [ -s "${f%.lean}.done" ] && continue
  lake env lean -Dbackward.match.sparseCases=false "$f" > "${f%.lean}.out"
  date > "${f%.lean}.done"
done
python3 -B summary.py "$out"
