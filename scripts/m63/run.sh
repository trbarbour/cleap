#!/usr/bin/env bash
# Step M63 (doc/TASK-LEAN-AFTER-692.md): the measurement behind doc/reports/REPORT-M63.md. Outside the build and CI. PROTOCOL.md says what is compared.
#   scripts/m63/run.sh DIR
# writes the requests DIR/*.in and the runs, checks them without Lean and prints the counts. Run it after `lake build`, on a machine that does nothing else.
# The systems come from fixed seeds, so all but the times is the same in each run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mkdir -p "$1" && cd "$1" && pwd)
(cd "$here" && lake build m63)
m63=$here/.lake/build/bin/m63
python3 -B "$here/cases.py" "$out"
for file in "$out"/m51/*.in; do "$m63" "$file" append 60 any > "${file%.in}.ran"; done
python3 -B "$here/cases.py" "$out" open

# FILE WAY: a way is POLICY.FACTS.DIVISORS.EARLY, or POLICY.FACTS.any for step M51's finder
run() { IFS=. read -r policy facts divisors early <<< "$2"; "$m63" "$out/$1.in" "$policy" "$facts" "$divisors" $early; }

ways=""
for facts in 60 30; do
  for policy in append dominance; do
    ways+=" $policy.$facts.any"
    for divisors in 100 1000; do ways+=" $policy.$facts.$divisors.never $policy.$facts.$divisors.sound"; done
  done
  for divisors in 100 1000; do ways+=" dominance.$facts.$divisors.copied"; done
  for divisors in 50+50 500+500; do ways+=" dominance.$facts.$divisors.never dominance.$facts.$divisors.sound"; done
  ways+=" both.$facts.1000.sound"
done
for set in open m33 m45 parts scaled tens thousands; do
  for k in 1 2 3; do
    order=$ways
    [ $k = 2 ] && order=$(tac -s ' ' <<< "$ways" | tr '\n' ' ')
    for way in $order; do
      # Without a limit for divisors `thousands` takes minutes for each run, so once is enough.
      if [ "$set" = thousands ] && [[ $way = *.any ]] && [ $k != 1 ]; then continue; fi
      run $set "$way" > "$out/$set.$way.$k"
    done
  done
done

# The four reported points, with less and more of each limit.
for policy in append dominance; do
  for divisors in 0 30 100 300 1000; do
    for pivots in 250 500 1000 2000 4000; do
      for early in never sound; do
        "$m63" "$out/lost.in" $policy 60 $divisors $early $pivots | sed "s/^/$policy\t$divisors\t$pivots\t$early\t/"
      done
    done
  done
done > "$out/lost.runs"
python3 -B "$here/summary.py" "$out"
