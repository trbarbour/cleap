#!/usr/bin/env bash
# Step M72 (doc/TASK-LEAN-AFTER-726.md): the comparison behind doc/reports/REPORT-M72.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m72/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about two hours. It starts processes that fail on purpose, each under a limit on time and memory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
(cd ../m33 && grep Client.lean corpus.sha256 | sha256sum --check --quiet)
python3 -B ../m33/cases.py "$out"
(cd "$out" && grep -v Client.lean "$here/../m33/corpus.sha256" | sha256sum --check --quiet)
(cd ../m33 && lake build M33 m33)
lake build
export LEAN_PATH=$(lake env printenv LEAN_PATH)
lean -Dbackward.match.sparseCases=false Check.lean
for part in controls empty client generated limits large; do python3 -B compare.py "$out" "$part"; done
python3 -B summary.py "$out"
