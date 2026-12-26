#!/usr/bin/env bash
# Step M107 (doc/TASK-LEAN-AFTER-928.md): the runs behind doc/reports/REPORT-M107.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m107/run.sh OUT
# writes the lines of the runs to OUT and prints the comparison. Run it after `lake build`, on a machine that does nothing else. It takes about 15 minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
python3 -B "$here/trials.py"
cd "$here"
lake build Trial Cases > /dev/null
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
lake env lean "${options[@]}" Runs.lean > "$out"
python3 -B "$here/summary.py" "$out"
echo "The command's own tests with each copy, and how many of the pinned outputs differ (expected: 0, and 1 for a repair in M98Tests):"
for tests in M48ConfirmTests M98Tests; do
  for copy in Now Depth Reading Place Numbers; do
    # A `#guard_msgs` that differs says so in one message.
    said=$(lake env lean "${options[@]}" ".lake/trials/Again/$copy$tests.lean" 2>&1 || true)
    echo "  $tests $copy: $(grep -c 'Docstring on `#guard_msgs` does not match' <<< "$said" || true)"
  done
done
