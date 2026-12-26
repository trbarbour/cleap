#!/usr/bin/env bash
# Step M81 (doc/TASK-LEAN-AFTER-754.md): the comparison behind doc/reports/REPORT-M81.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m81/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about two hours. It stops at a client request whose message differs between the arms, at a changed record that is accepted, and
# at an axiom other than `propext` and `Quot.sound`.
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
python3 -B compare.py "$out" client
python3 -B summary.py "$out" slow | tr '\n' '\0' | xargs -0 python3 -B compare.py "$out" repeats
for part in generated controls; do python3 -B compare.py "$out" "$part"; done
python3 -B summary.py "$out"
