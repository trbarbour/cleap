#!/usr/bin/env bash
# Step M83 (doc/TASK-LEAN-AFTER-754.md): the measurement behind doc/reports/REPORT-M83.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m83/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# Step M63's requests are made in DIR/m63, unless they are there. The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1/m63" && cd "$1" && pwd)
(cd "$here" && lake build m83)
m83=$here/.lake/build/bin/m83
if [ ! -e "$out/m63/open.in" ]; then
  (cd "$here/../m63" && lake build m63)
  python3 -B "$here/../m63/cases.py" "$out/m63"
  for file in "$out"/m63/m51/*.in; do "$here/../m63/.lake/build/bin/m63" "$file" append 60 any > "${file%.in}.ran"; done
  python3 -B "$here/../m63/cases.py" "$out/m63" open
fi
python3 -B "$here/cases.py" "$out"
for set in open m33 m45 parts scaled tens thousands long stretched long2 stretched2 joined; do
  for k in 1 2 3; do
    ways="m63 any+any 64+64 64+128 128+128"
    [ $k = 2 ] && ways="128+128 64+128 64+64 any+any m63"
    for way in $ways; do "$m83" "$out/$set.in" "$way" > "$out/$set.$way.$k"; done
  done
  for way in 32+32 32+64 32+128 64+256 64+any; do "$m83" "$out/$set.in" "$way" > "$out/$set.$way.1"; done
  for way in any+any 64+64 64+128 128+128; do "$m83" "$out/$set.in" "$way" sums > "$out/$set.$way.sums"; done
done
python3 -B "$here/summary.py" "$out"
