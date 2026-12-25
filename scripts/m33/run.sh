#!/usr/bin/env bash
# Step M33 (doc/TASK-LEAN-AFTER-588.md): the comparison behind doc/reports/REPORT-M33.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m33/run.sh DIR
# Run it after `lake build`, on a machine that does nothing else: about three hours, most of it for whole commands. The requests and the answers are the same in each
# run (`corpus.sha256`). It stops at evidence that doesn't check, at two finders that contradict each other, at a client request that `table` answers otherwise than
# the generated command, and at an axiom other than `propext` and `Quot.sound`.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
cd "$here"
python3 -B client.py --check
python3 -B cases.py "$out"
(cd "$out" && grep -v Client.lean "$here/corpus.sha256" | sha256sum --check --quiet)
lake build M33 m33
export LEAN_PATH=$(lake env printenv LEAN_PATH)
request_file() { if [ "$1" = client ]; then echo client; else echo "$out/$1.in"; fi; }
sets=(client narrow wide equalities neighbours permuted regression)
for set in "${sets[@]}"; do .lake/build/bin/m33 replies "$(request_file "$set")" > "$out/$set.replies"; done
for set in "${sets[@]}"; do .lake/build/bin/m33 time "$(request_file "$set")" 5 > "$out/$set.times"; done
for set in "${sets[@]}"; do
  { echo "import Prove"; if [ "$set" = client ]; then echo "import Client"; fi; echo "m33_check \"$(request_file "$set")\""; } > "$out/check_$set.lean"
  (cd "$out" && lean -j1 -Dbackward.match.sparseCases=false -DmaxHeartbeats=0 "check_$set.lean") > "$out/$set.kernel"
done
(cd "$out" && printf 'import Prove\nimport Client\nm33_command\n' > command.lean && lean -j1 -Dbackward.match.sparseCases=false -DmaxHeartbeats=0 command.lean)
for part in sample memory cold table show; do python3 -B cold.py "$out" "$part"; done
python3 -B summary.py "$out"
