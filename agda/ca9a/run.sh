#!/usr/bin/env bash
# Step CA9A's isolated run (doc/TASK-CA9A.md), with Nix installed and by hand; CI doesn't run it:
#
#     agda/ca9a/run.sh [measure]
#
# It enters the pinned toolchain and works on a copy. It compiles Main.agda, which imports the checked maps of
# clients/CA9A, and compares its answers with expected.txt, which was not made by this program. With `measure` it also
# times the routes and the checking of each module, and reports what was generated.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca9a/run.sh" "$@")"
fi
fail() { echo "ca9a: $*" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
cp -r "$here/src" "$here/clients" "$here/ca9a" "$here/cleap-agda.agda-lib" "$tmp/"
cd "$tmp"
modules=(Canonical Labels Products Naturals Structured)

seconds() { local s=$EPOCHREALTIME; "$@" >/dev/null || fail "failed: $*"; awk "BEGIN { printf \"%.2f\", $EPOCHREALTIME - $s }"; }

# What the modules import is checked once first, so the times are those of the modules themselves.
for m in "${modules[@]}"; do agda "clients/CA9A/$m.agda" >/dev/null || fail "$m.agda is not accepted"; done
if [ "${1:-}" = measure ]; then
  for m in "${modules[@]}"; do
    for run in 1 2 3; do
      [ -n "$(find . -path "*/CA9A/$m.agdai" -print -delete)" ] || fail "no interface file of $m"
      echo "check $m, run $run: $(seconds agda "clients/CA9A/$m.agda") s"
    done
  done
fi

# The driver postulates input and output, so this library file can't say --safe.
cd ca9a
printf 'name: ca9a\ninclude: . ../src ../clients\nflags: -W error\n' > ca9a.agda-lib
agda --compile --compile-dir=out Main.agda > compile.log 2>&1 || { grep -v '^Compiling\|^\[' compile.log; fail "Main.agda is not compiled"; }
while IFS= read -r line; do
  input=${line%% =>*}; want=${line#*=> }
  got=$(./out/Main <<<"$input") || fail "no answer to: $input"
  [ "$got" = "$want" ] || fail "'$got' to '$input'; expected '$want'"
done < expected.txt
echo "ca9a: compiled, and $(wc -l < expected.txt) answers as expected"

if [ "${1:-}" = measure ]; then
  echo "generated Haskell: $(find out/MAlonzo -name '*.hs' | wc -l) modules, $(find out/MAlonzo -name '*.hs' -exec cat {} + | wc -c) bytes"
  if find out/MAlonzo -name '*.hs' | grep -E 'Cubical|Structured|Univalence'; then fail "a module of the Cubical comparison is compiled"; fi
  for input in "native 100000 100000 10" "peano 100000 100000 10" "native 100000 100000 20" "peano 100000 100000 20" \
               "decode 5 0 18" "derived 5 0 18" "decode 5 0 20" "derived 5 0 20"; do
    for run in 1 2 3; do echo "time $input, run $run: $(seconds ./out/Main <<<"$input") s"; done
  done
fi
