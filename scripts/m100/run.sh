#!/usr/bin/env bash
# Step M100 (doc/TASK-LEAN-AFTER-867.md): the comparison behind doc/reports/REPORT-M100.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m100/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about an hour. It stops at a request whose message differs between the arms, and where the kernel refuses a right record.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
(cd ../m33 && grep Client.lean corpus.sha256 | sha256sum --check --quiet)
python3 -B ../m33/cases.py "$out"
(cd "$out" && grep -v Client.lean "$here/../m33/corpus.sha256" | sha256sum --check --quiet)
(cd ../m33 && lake build M33 m33)
(cd ../.. && lake build Cleap.Tests.M100Tests)
lake build
export LEAN_PATH=$(lake env printenv LEAN_PATH)
for part in open answers against generated; do python3 -B compare.py "$out" "$part"; done
python3 -B summary.py "$out"
