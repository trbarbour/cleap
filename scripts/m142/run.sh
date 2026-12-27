#!/usr/bin/env bash
# Step M142 (doc/TASK-LEAN-AFTER-1033.md): the measurement behind doc/reports/REPORT-M142.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m142/run.sh DIR    after `lake build`, on a machine that does nothing else. Everything but the times and the memory is the same in each run.
#   scripts/m142/evidence.py scripts/m142/recorded    reads the recorded run again
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m142)
python3 -B "$here/cases.py" "$out/streams"
m142="$here/.lake/build/bin/m142"
each() { # what to do with each set, kind and limit
  for set in fresh unit sparse difference mixed later held; do
    for part in turns:200 seeds:200 edit:200 grow:200 turns:20 seeds:20; do "$1" "$set" "${part%:*}" "${part#*:}" | sed "s/^/$set\t${part%:*}\t${part#*:}\t/"; done
  done
}
follow() { "$m142" trace "$out/streams/$1.$2" "$3"; }
clock() { "$m142" "$out/streams/$1.$2" "$3" 5; }
each follow | xz -9 > "$out/trace.tsv.xz"
each clock | xz -9 > "$out/times.tsv.xz"
for set in fresh unit sparse difference mixed later held; do
  for way in nothing names how both; do "$m142" hold "$out/streams/$set.turns" "$way" 100 | sed "s/^/$set\t/"; done
done > "$out/held.tsv"
python3 -B "$here/evidence.py" "$out"
