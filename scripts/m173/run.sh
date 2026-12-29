#!/usr/bin/env bash
# Step M173 (doc/TASK-LEAN-AFTER-1314.md): the measurement behind doc/reports/REPORT-M173.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m173/run.sh DIR    after `lake build`, and `pip install z3-solver`, on a machine that does nothing else. Everything but the times is the same in each run.
#   scripts/m173/candidates.py DIR, then in scripts/m173 `M173=DIR/candidates.old lake lean Replay.lean`: the kernel on the derivations for the candidates
#   scripts/m173/evidence.py scripts/m173/recorded [DIR]    reads the recorded run again, and says whether that of DIR is the same but for the times
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m173)
[ -e "$out/truth.tsv.xz" ] || python3 -B "$here/cases.py" "$out"
m173="$here/.lake/build/bin/m173"
sets="fresh unit sparse difference mixed later held drawn coarse unseen strange"
for set in $sets; do "$m173" trace "$out/requests/$set" 200 | sed "s/^/$set\t/"; done | xz -9e > "$out/trace.tsv.xz"
for set in $sets; do "$m173" time "$out/requests/$set" 200 5 | sed "s/^/$set\t/"; done | xz -9e > "$out/times.tsv.xz"
python3 -B "$here/evidence.py" "$out"
