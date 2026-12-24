#!/usr/bin/env bash
# Called by `run.sh pilot <compiler>`: the tests of agda/scripts/check.sh under another compiler. Unlike that script, it
# goes on after a failure, and reports each verdict and the seconds that each group took. The pilot's files, the options
# and the expected answers are the pilot's own; only the library is changed, as said below.
set -euo pipefail
real=$1; pilot=$here/..
"$real" --version | head -1
cp -r "$CUBICAL" "$tmp/cubical"; chmod -R u+w "$tmp/cubical"
version=$("$real" --numeric-version)
if [[ $version != 2.8.* ]]; then
  # Agda 2.9.0 dropped the fixities of three primitives; this is the library's own fix, its commit c2d05f79 (step CA7).
  sed -i -E 's/(primIMin +to )_∧_/\1infixr 20 _∧_/; s/(primIMax +to )_∨_/\1infixr 20 _∨_/; s/(primINeg +to )~_/\1infix 30 ~_/' \
    "$tmp/cubical/Cubical/Core/Primitives.agda"
fi
if ! grep -q "ℓ'" "$("$real" --print-agda-data-dir)/lib/prim/Agda/Builtin/Cubical/Glue.agda"; then
  # Pull request 9033 leaves one universe level in the Glue primitives.
  echo "library change for one level: agda/caf1/one-level.patch"
  patch -s -p1 -d "$tmp/cubical" < "$here/one-level.patch"
fi
mkdir "$tmp/bin"; echo "$tmp/cubical/cubical.agda-lib" > "$tmp/libraries"
printf '#!%s\nexec %q --library-file=%q "$@"\n' "$(command -v bash)" "$real" "$tmp/libraries" > "$tmp/bin/agda"; chmod +x "$tmp/bin/agda"
export PATH=$tmp/bin:$PATH
copy=$tmp/copy; mkdir "$copy"; cp -r "$pilot/src" "$pilot/clients" "$pilot/test" "$pilot/cleap-agda.agda-lib" "$copy"; cd "$copy"
# The name of the error, or of a warning that counts as one where there is no other.
error_of() {
  awk 'match($0, /error: \[[A-Za-z.]+\]/) && !e { e=substr($0, RSTART+8, RLENGTH-9) }
       match($0, /warning: -W\[no\][A-Za-z.]+/) && !w { w="warning " substr($0, RSTART+15, RLENGTH-15) }
       END { print e ? e : w }'
}
export -f error_of
# The first differences. `diff` fails when it finds some, which must not end the run.
differences() { { diff "$1" "$2" || true; } | sed -n 1,5p; }
start=$SECONDS; took() { echo "seconds: $1: $((SECONDS - start))"; start=$SECONDS; }

agda src/Univalence/Occurrences.agda > /dev/null 2>&1 || true; agda src/Univalence/Compare.agda > /dev/null 2>&1 || true
took "the library and the largest proofs"
good=0; files=$(find src clients -name '*.agda' -not -path 'clients/main/*' | LC_ALL=C sort)
for f in $files; do if out=$(agda "$f" 2>&1); then good=$((good + 1)); else echo "NOT ACCEPTED $f: $(error_of <<<"$out")"; fi; done
echo "accepted: $good of $(wc -w <<<"$files") files"; took "the other accepted files"

# The library's modules that use Glue by any of its names, against a stricter rule for it. Its experiments and its indexes of
# papers are left out.
(cd "$tmp/cubical"; { echo '{-# OPTIONS --safe --cubical #-}'; echo 'module UsesOfGlue where'
  grep -rlwE 'Glue|unglue|primGlue' Cubical --include='*.agda' | grep -vE '^Cubical/(Experiments|Papers)/|/CP2|/BrunerieExperiments' | LC_ALL=C sort |
    sed 's/\.agda$//; s#/#.#g; s/^/import /'; } > UsesOfGlue.agda
  if out=$(agda UsesOfGlue.agda 2>&1); then echo "library: accepted $(grep -c '^import' UsesOfGlue.agda) modules that use Glue"; else echo "library: NOT ACCEPTED: $(error_of <<<"$out")"; fi)
took "the library's uses of Glue"

refusal() {
  local f=$1 want why out
  want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f"); why=$(sed -n 's/^-- because: //p' "$f")
  if out=$(agda "$f" 2>&1); then echo "ACCEPTED, should be refused: $f"
  elif ! grep -qF "[$want]" <<<"$out"; then echo "refused, for $(error_of <<<"$out") and not $want$(if grep -qF -- "$why" <<<"$out"; then echo ", with the same reason"; fi): $f"
  elif ! grep -qF -- "$why" <<<"$out"; then echo "refused with $want, in other words: $f"
  else echo same; fi
}
export -f refusal
find test/refused -name '*.agda' -print0 | sort -z | xargs -0 -P "$(nproc)" -I{} bash -c 'refusal "$1"' _ {} | sort | uniq -c
took "refusals"

mkdir "$tmp/faulty"; cp -r src test cleap-agda.agda-lib "$tmp/faulty"; (cd "$tmp/faulty"
  sed -i 's/^\(  liftTerm Γ (goLeft p) a >>=ʳ λ aᴸ → liftArgs Γ \)(goRight p) as/\1p as/' src/Kics/Lift.agda
  if cmp -s src/Kics/Lift.agda "$copy/src/Kics/Lift.agda"; then echo "the fault was not put in"; fi
  for f in src/Kics/Examples test/refused/SharedSupply src/Reuse; do
    if out=$(agda $f.agda 2>&1); then echo "faulty generator: accepted $f"; else echo "faulty generator: refused $f ($(error_of <<<"$out"))"; fi
  done)

# Step CA8's fault: a call gets the supply of its whole clause. Only the clients that ask for a proof may refuse it.
mkdir "$tmp/collision"; cp -r src clients test cleap-agda.agda-lib "$tmp/collision"; (cd "$tmp/collision"
  sed -i -e 's/^goLeft goRight under : Place → Place$/whole : Place → Place\nwhole (place k _) = place k []\n&/' \
    -e 's/^\( *inr (def fᴸ (vArg (supplyTerm (\)goLeft p)/\1whole p)/' src/Kics/Lift.agda
  if cmp -s src/Kics/Lift.agda "$copy/src/Kics/Lift.agda"; then echo "the second fault was not put in"; fi
  for f in test/refused/RecursiveCollision clients/SearchPlain clients/SearchCertified clients/SearchWithEvidence; do
    if out=$(agda $f.agda 2>&1); then echo "second fault: accepted $f"; else echo "second fault: refused $f ($(error_of <<<"$out"))"; fi
  done)
took "mutations"

for mode in cubical-compatible erased-cubical; do
  r=$tmp/route-$mode; mkdir "$r"; cp -r "$pilot/src" "$pilot/driver" "$r"; (cd "$r"
    rm -r src/Univalence src/Smoke.agda; printf 'name: route\ninclude: src driver\nflags: -W error\n' > route.agda-lib
    grep -rl -- '--cubical-compatible' src driver | xargs sed -i "s/--cubical-compatible/--$mode/"
    if ! out=$(agda --compile --compile-dir=out driver/Main.agda 2>&1); then echo "route $mode: NOT COMPILED: $(error_of <<<"$out")"; exit; fi
    if ! ./out/Main > printed; then echo "route $mode: FAILED WHEN RUN"; exit; fi
    sed '/^-- generated$/,$d' printed | while read -r name status answers; do
      echo "$name $status $(tr ' ' '\n' <<<"$answers" | LC_ALL=C sort | tr '\n' ' ')" | sed 's/ *$//'; done > answers
    sed '1,/^-- generated$/d' printed > generated
    if cmp -s answers "$pilot/expected/answers.txt"; then echo "route $mode: the expected answers"; else echo "route $mode: OTHER ANSWERS"; differences "$pilot/expected/answers.txt" answers; fi
    if cmp -s generated "$pilot/expected/generated.txt"; then echo "route $mode: the expected generated code"; else echo "route $mode: other generated code"; differences "$pilot/expected/generated.txt" generated; fi)
done
took "routes, compiled and run"

cd clients
# answered <program> <table>: does it answer each input as expected? In step CA8's table the status and the bag of answers
# are apart, as in check.sh.
answered() {
  local input status answer out
  if [ -n "$2" ]; then
    while IFS='|' read -r input status answer; do
      read -r input <<<"$input"; read -r status <<<"$status"; read -r answer <<<"$answer" || true
      out=$(printf '%s\n' "$input" | "$1") || return 1
      [ "${out%% *}" = "$status" ] || return 1
      out=$(tr ' ' '\n' <<<"$out" | tail -n +2 | LC_ALL=C sort | tr '\n' ' '); [ "${out% }" = "$answer" ] || return 1
    done < "$2"
  else
    while read -r input answer; do out=$(printf '%s\n' "$input" | "$1") || return 1; [ "$out" = " $answer" ] || return 1; done < expected.txt
  fi
}
for f in main/Main*.agda; do
  name=$(basename "$f" .agda); want=$(sed -n 's/^-- expect: \([A-Za-z.]*\)$/\1/p' "$f"); table=$(sed -n 's/^-- table: //p' "$f")
  if out=$(agda --compile --compile-dir="../$name" "$f" 2>&1); then
    if [ -n "$want" ]; then echo "client $name: COMPILED, expected $want"
    elif answered "../$name/$name" "$table"; then echo "client $name: compiled, the expected answers"
    else echo "client $name: OTHER ANSWERS"; fi
  else
    got=$(error_of <<<"$out"); if [ "$got" = "$want" ]; then echo "client $name: not compiled, as expected ($want)"; else echo "client $name: NOT COMPILED ($got)"; fi
  fi
done
took "clients, compiled and run"
