#!/usr/bin/env bash
# Step CA10D's isolated run (doc/reports/REPORT-CA10D.md), with Nix installed and by hand; CI doesn't run it:
#
#     agda/ca10d/run.sh                 compile the driver and compare both stores with expected.txt
#     agda/ca10d/run.sh measure [n]     then measure, with n samples of each request (default 5); needs python3
#
# It enters the pinned toolchain and works on a copy.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca10d/run.sh" "$@")"
fi
fail() { echo "ca10d: $*" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
cp -r "$here/src" "$here/clients" "$here/ca10d" "$tmp/"
cd "$tmp/ca10d"
# The driver postulates input and output, so this library file can't say --safe.
printf 'name: ca10d\ninclude: . ../src ../clients\nflags: -W error\n' > ca10d.agda-lib
agda --version | head -1
# `-rtsopts` lets a run be asked for its allocation. It changes no generated code; other flags are Agda's own.
start=$EPOCHREALTIME
agda --compile --compile-dir="$tmp/out" --ghc-flag=-rtsopts Main.agda > compile.log 2>&1 || { tail -20 compile.log; fail "Main.agda is not compiled"; }
echo "compiled in $(awk "BEGIN { printf \"%.0f\", $EPOCHREALTIME - $start }") s: $(find "$tmp/out" -name '*.hs' | wc -l) Haskell modules, program of $(stat -c %s "$tmp/out/Main") bytes"

runs=0
while IFS= read -r line; do
  request=${line%% = *} want=${line#* = }
  for store in l t; do
    got=$(printf '%s %s\n' "$store" "$request" | "$tmp/out/Main") || fail "store $store fails on '$request'"
    [ "$got" = "$want" ] || fail "store $store answers '$got' to '$request'; expected '$want'"
    runs=$((runs + 1))
  done
done < <(grep -v '^#' expected.txt)
[ "$runs" -gt 0 ] || fail "nothing was run"
echo "$runs runs answered as expected"
[ "${1:-}" = measure ] || exit 0
python3 "$tmp/ca10d/measure.py" "$tmp/out/Main" "${2:-5}"
