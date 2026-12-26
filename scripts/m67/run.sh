#!/usr/bin/env bash
# Step M67 (doc/TASK-LEAN-AFTER-726.md): the comparison behind doc/reports/REPORT-M67.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m67/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about an hour. It stops at evidence that the kernel refuses, at a wrong list that it accepts, and
# at an axiom other than `propext` and `Quot.sound`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
(cd ../m33 && grep Client.lean corpus.sha256 | sha256sum --check --quiet)
python3 -B ../m33/cases.py "$out"
(cd "$out" && grep -v Client.lean "$here/../m33/corpus.sha256" | sha256sum --check --quiet)
lake build
export LEAN_PATH=$(lake env printenv LEAN_PATH)
file() { if [ "$1" = client ]; then echo client; else echo "$out/$1.in"; fi; }
step() { case $1 in client) echo 1;; wide) echo 40;; *) echo 100;; esac; }
lean_on() { # COMMAND SOURCE [REPEAT]
  { echo "import Cost"; if [ "$2" = client ]; then echo "import Client"; fi; echo "$1 \"$(file "$2")\" $(step "$2") ${3-}"; } > "$out/$1.lean"
  (cd "$out" && lean -j1 -Dbackward.match.sparseCases=false -DmaxHeartbeats=0 "$1.lean")
}
: > "$out/raw.txt"
for repeat in 0 1 2; do lean_on m67_cost client $repeat >> "$out/raw.txt"; done
for repeat in 0 1; do for set in wide equalities permuted; do lean_on m67_cost $set $repeat >> "$out/raw.txt"; done; done
: > "$out/controls.txt"
for set in client wide equalities permuted; do lean_on m67_controls $set >> "$out/controls.txt"; done
python3 -B summary.py "$out"
