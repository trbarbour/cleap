#!/usr/bin/env bash
# Step M39 (doc/TASK-LEAN-AFTER-625.md): the comparison behind doc/reports/REPORT-M39.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m39/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about four hours, most of it for whole commands. It uses the harness of step M33 as it is. The requests and answers are the same in
# each run (`corpus.sha256`). It stops at two plans that contradict each other, at an answer of today's command that a plan loses, and at an axiom other than `propext` and `Quot.sound`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
python3 -B ../m33/cases.py "$out"
(cd "$out" && grep -v Client.lean "$here/../m33/corpus.sha256" | sha256sum --check --quiet)
python3 -B rows.py "$out"
(cd "$out" && sha256sum --check --quiet "$here/corpus.sha256")
(cd ../m33 && lake build m33)
lake build M39 m39
export LEAN_PATH=$(lake env printenv LEAN_PATH)
request_file() { if [ "$1" = client ]; then echo client; else echo "$out/$1.in"; fi; }
for set in client narrow wide equalities neighbours permuted; do .lake/build/bin/m39 answers "$(request_file "$set")" > "$out/$set.answers"; done
for family in many loop planted large; do for kind in sum near; do .lake/build/bin/m39 challenge "$out/$family-$kind.in" > "$out/$family-$kind.challenge"; done; done
for part in warm show worst cold; do python3 -B plans.py "$out" "$part"; done
python3 -B summary.py "$out"
