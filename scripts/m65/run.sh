#!/usr/bin/env bash
# Step M65 (doc/TASK-LEAN-AFTER-726.md): the comparison behind doc/reports/REPORT-M65.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m65/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about two hours. The requests and the messages are the same in each run. It stops at a client
# request whose message differs between the arms, at a control that doesn't end as PROTOCOL.md requires, and at an axiom other than `propext` and `Quot.sound`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
python3 -B today.py --check
(cd ../m33 && grep Client.lean corpus.sha256 | sha256sum --check --quiet)
python3 -B ../m33/cases.py "$out"
(cd "$out" && grep -v Client.lean "$here/../m33/corpus.sha256" | sha256sum --check --quiet)
(cd ../m33 && lake build M33 m33)
lake build
export LEAN_PATH=$(lake env printenv LEAN_PATH)
lean -Dbackward.match.sparseCases=false Check.lean
for part in client repeats limits generated controls; do python3 -B compare.py "$out" "$part"; done
./large.sh "$out"
python3 -B summary.py "$out"
