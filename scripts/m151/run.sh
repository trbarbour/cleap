#!/usr/bin/env bash
# Step M151 (doc/TASK-LEAN-AFTER-1147.md): the measurement behind doc/reports/REPORT-M151.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m151/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times and the memory is the same in each run.
#   scripts/m151/evidence.py scripts/m151/recorded    reads the recorded run again
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m151)
python3 -B "$here/cases.py" "$out/streams"
m151="$here/.lake/build/bin/m151"
sets="fresh unit sparse difference mixed later held drawn"
each() { # what to do with each set, kind and limit
  for set in $sets; do
    for part in turns:200 seeds:200 edit:200 grow:200 rise:200 turns:20 seeds:20; do "$1" "$set" "${part%:*}" "${part#*:}" | sed "s/^/$set\t${part%:*}\t${part#*:}\t/"; done
  done
}
follow() { "$m151" trace "$out/streams/$1.$2" "$3"; }
clock() { "$m151" "$out/streams/$1.$2" "$3" 5; }
each follow | xz -9 > "$out/trace.tsv.xz"
each clock | xz -9 > "$out/times.tsv.xz"
for set in $sets; do
  for way in nothing names how both regain shared late; do
    for asked in 0 1; do "$m151" hold "$out/streams/$set.turns" "$way" "$asked" 100 | sed "s/^/$set\t/"; done
  done
done > "$out/held.tsv"
python3 -B "$here/evidence.py" "$out"
