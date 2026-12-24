#!/usr/bin/env bash
# Step CA9B: the stores compiled and run (doc/reports/REPORT-CA9B.md). Run by hand; the study's check covers the modules
# in agda/clients/CA9B and agda/test/refused/CA9B, and doesn't run this.
#
#     agda/ca9b/check.sh          the check
#     agda/ca9b/check.sh costs    the check, then seconds and peak memory on longer scripts
#
# It uses the study's pinned toolchain and works on a copy.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca9b/check.sh" "$@")"
fi
fail() { echo "ca9b: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/clients" "$here/ca9b" "$tmp/"
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
cd "$tmp/ca9b"

agda --version | head -1
out=$(agda --compile --compile-dir="$tmp/out" Main.agda 2>&1) || fail "the driver is not compiled: $out"

# Every script on every store, one run of the same program for each.
runs=0
while read -r script good faulty; do
  [ "$script" != . ] || script=
  for store in l t r n a; do
    want=$good; [ "$store" != a ] || want=$faulty
    got=$(printf '%s\n' "$store$script" | "$tmp/out/Main") || fail "store $store fails on '$script'"
    [ "${got// /-}" = "$want" ] || fail "store $store prints '$got' for '$script'; expected '$want'"
    runs=$((runs + 1))
  done
done < <(grep -v '^#' expected.txt)
[ "$runs" -gt 0 ] || fail "no script was run"
echo "scripts: $runs runs printed what was expected, the faulty store's its own column"

# What is generated: the definitions that run, and no proof.
generated=$(cd "$tmp/out/MAlonzo/Code" && find . -path './CA9B/*' -name '*.hs' | LC_ALL=C sort | tr '\n' ' ')
[ "$generated" = "./CA9B/Clients.hs ./CA9B/Contract.hs ./CA9B/Keys.hs ./CA9B/Script.hs ./CA9B/Stores.hs " ] || fail "other modules are generated: $generated"
[ ! -e "$tmp/out/MAlonzo/Code/Cubical" ] || fail "a module of the Cubical library is generated"
echo "generated: $generated($(find "$tmp/out" -name '*.hs' | wc -l) modules, $(find "$tmp/out" -name '*.hs' -exec cat {} + | wc -c) bytes of Haskell in all)"

# The quotient: accepted by Agda, and refused by the backend for the mode it needs.
want=$(sed -n 's/^-- expect: //p' MainQuotient.agda)
out=$(agda MainQuotient.agda 2>&1) || fail "MainQuotient.agda is not accepted: $out"
if out=$(agda --compile --compile-dir="$tmp/out-quotient" MainQuotient.agda 2>&1); then fail "the quotient is compiled; expected $want"; fi
grep -qF "[$want]" <<<"$out" || fail "the quotient is refused, but not with $want: $out"
echo "quotient: accepted, not compiled as expected ($want)"

[ "${1:-}" = costs ] || exit 0
# y is written once at the start and x many times after; then y is read many times. So the binding looked for lies at the
# far end of a list, or under as many updates of a table.
repeat() { printf "%.0s$2" $(seq "$1"); }
TIMEFORMAT='%U'
echo "writes reads store: user seconds of three runs"
for size in "200000 0" "0 200000" "10000 2000" "20000 2000" "20000 4000"; do
  read -r writes reads <<<"$size"
  for store in l t r n; do
    { printf '%s' "${store}wy1"; [ "$writes" = 0 ] || repeat "$writes" wx2; [ "$reads" = 0 ] || repeat "$reads" ry; echo; } > "$tmp/script"
    printf '%s %s %s:' "$writes" "$reads" "$store"
    for _ in 1 2 3; do printf ' %s' "$({ time "$tmp/out/Main" < "$tmp/script" > "$tmp/printed"; } 2>&1)"; done
    echo
    [ "$(wc -c < "$tmp/printed")" = $((reads + 3)) ] || fail "a long script printed $(wc -c < "$tmp/printed") characters"
  done
done
