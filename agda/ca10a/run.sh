#!/usr/bin/env bash
# Step CA10A's isolated run (doc/TASK-CA10A.md), with Nix installed and by hand; CI doesn't run it:
#
#     agda/ca10a/run.sh
#
# It enters the pinned toolchain and works on a copy.
#   1. For each module of clients/CA10A, a fresh dependency graph: the project's modules that it reaches must be those
#      in closures.txt, each with the core's options and no others.
#   2. The program is compiled. Its answers must be those in expected.txt, which was written by hand, and the
#      modules generated for the consumer alone must be those in generated.txt.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca10a/run.sh" "$@")"
fi
fail() { echo "ca10a: $*" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
core='{-# OPTIONS --safe --cubical-compatible #-}'

# reached <module>: the modules that it reaches, itself included, those of Agda's own left out.
reached() {
  local file m text
  file=clients/${1//.//}.agda
  agda --dependency-graph="$1.dot" "$file" > "$1.log" 2>&1 || { cat "$1.log" >&2; return 1; }
  sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' "$1.dot" | grep -v '^Agda\.' | LC_ALL=C sort > "$1.reached"
  [ -s "$1.reached" ] || { echo "no modules in the graph of $1" >&2; return 1; }
  while IFS= read -r m; do
    text=src/${m//.//}.agda; [ -e "$text" ] || text=clients/${m//.//}.agda
    [ "$(grep OPTIONS "$text")" = "$core" ] || { echo "$1 reaches $m, which has other options" >&2; return 1; }
  done < "$1.reached"
  echo "$1:" $(cat "$1.reached")
}

mkdir "$tmp/plain"
cp -r "$here/src" "$here/clients" "$here/ca10a" "$here/cleap-agda.agda-lib" "$tmp/plain/"

cd "$tmp/plain"
for m in Answers Provider Consumer Scores FromSource FromSearch Examples Controls Served; do reached "CA10A.$m"; done > "$tmp/closures.txt"
diff "$here/ca10a/closures.txt" "$tmp/closures.txt" || fail "the modules reached aren't those of closures.txt"
echo "ca10a: $(wc -l < "$tmp/closures.txt") roots reach only the recorded modules, all in the core's mode"

# The driver postulates input and output, so this library file can't say --safe.
cd "$tmp/plain/ca10a"
printf 'name: ca10a\ninclude: . ../src ../clients\nflags: -W error\n' > ca10a.agda-lib
generated() { find "$1/MAlonzo/Code" -name '*.hs' | sed -e "s|^$1/MAlonzo/Code/||" -e 's/\.hs$//' -e 's|/|.|g' | grep -v '^Agda\.' | LC_ALL=C sort; }
agda --compile --no-main --ghc-dont-call-ghc --compile-dir=alone ../clients/CA10A/Consumer.agda > alone.log 2>&1 || { cat alone.log; fail "the consumer isn't translated"; }
generated alone | diff "$here/ca10a/generated.txt" - || fail "the modules generated for the consumer aren't those of generated.txt"
agda --compile --compile-dir=out Main.agda > compile.log 2>&1 || { grep -v '^Compiling\|^\[' compile.log; fail "Main.agda isn't compiled"; }
while IFS= read -r line; do
  input=${line%% =>*}; want=${line#*=> }
  got=$(./out/Main <<<"$input" | paste -sd'|' | sed 's/|/ | /') || fail "no answer to: $input"
  [ "$got" = "$want" ] || fail "'$got' to '$input'; expected '$want'"
done < expected.txt
echo "ca10a: compiled, and $(wc -l < expected.txt) answers as expected"
echo "ca10a: generated for the whole program: $(generated out | wc -l) modules of the project"
[ -z "$(generated out | grep -E '^(Cubical|Univalence)')" ] || fail "a Cubical module is compiled"
