#!/usr/bin/env bash
# Step M107 (doc/TASK-LEAN-AFTER-928.md): the runs behind doc/reports/REPORT-M107.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m107/run.sh OUT
# writes the lines of the runs to OUT and prints the comparison. Run it after `lake build`, on a machine that does nothing else. It takes about 25 minutes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
python3 -B "$here/trials.py"
cd "$here"
lake build Trial Cases > /dev/null
options=(-Dbackward.match.sparseCases=false -DautoImplicit=false)
lake env lean "${options[@]}" Runs.lean > "$out"
python3 -B "$here/summary.py" "$out"
# Everything else that a copy's tests say is an error of the trial: the file must pass, or fail in the one pinned refusal of M98Tests that a repair changes.
echo "A public number that is itself a long computation:"
python3 -B "$here/memory.py"
echo "The command's own tests with each copy:"
for tests in M48ConfirmTests M98Tests; do
  for copy in Now Depth Reading Place Numbers Narrow; do
    file=.lake/trials/Again/$copy$tests.lean
    want=0
    if [ "$tests" = M98Tests ] && [ "$copy" != Now ]; then want=1; fi
    status=0
    said=$(lake env lean "${options[@]}" "$file" 2>&1) || status=$?
    # A `#guard_msgs` that differs gives two errors: what the command said, and that it differs.
    errors=$(grep -c "^$file:[0-9]*:[0-9]*: error" <<< "$said" || true)
    lost=$(grep -c '^- error: maximum recursion depth has been reached$' <<< "$said" || true)
    differ=$(grep -c 'Docstring on `#guard_msgs` does not match' <<< "$said" || true)
    if [ "$status $errors $differ $lost" != "$want $((2 * want)) $want $want" ]; then
      echo "$tests $copy: exit $status, $errors errors, $differ differ" >&2
      printf '%s\n' "$said" >&2
      exit 1
    fi
    echo "  $tests $copy: $([ "$want" = 0 ] && echo "as pinned" || echo "as pinned, but for the refusal that was lost")"
  done
done
