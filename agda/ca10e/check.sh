#!/usr/bin/env bash
# Step CA10E's replay (doc/reports/REPORT-CA10E.md), with Nix installed and by hand; CI doesn't run it:
#
#     agda/ca10e/check.sh             the check
#     agda/ca10e/check.sh search      without the root Source, whose imports from CA8 take nearly all the time
#     agda/ca10e/check.sh record      the check, but write what each root reaches to agda/ca10e/closure.txt
#
# It enters the pinned toolchain and works on a copy that has neither the Cubical library nor src/Univalence. From no
# interface files it checks each module of clients/CA10E as a root, asks Agda what the root reaches, however far away,
# and compares that with closure.txt. Every module of ours that is reached must ask for the core's options and no others.
# Then each file of test/refused/CA10E must be refused as it says.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca10e/check.sh" "$@")"
fi
fail() { echo "ca10e: $*" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
mkdir "$tmp/clients" "$tmp/refused"
cp -r "$here/src" "$tmp/"
rm -r "$tmp/src/Univalence" "$tmp/src/Smoke.agda"
cp -r "$here/clients/CA10E" "$tmp/clients/"
cp -r "$here/test/refused/CA10E" "$tmp/refused/"
cd "$tmp"
printf 'name: ca10e\ninclude: src clients refused\nflags: --safe -W error\n' > ca10e.agda-lib
agda --version | head -1

roots=(Budgets Fuel Controls Source)
[ "${1:-}" != search ] || roots=(Budgets Fuel Controls)
for root in "${roots[@]}"; do
  out=$(agda --dependency-graph=graph.dot "clients/CA10E/$root.agda" 2>&1) || fail "$root is not accepted: $out"
  sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' graph.dot | LC_ALL=C sort > reached
  [ -s reached ] || fail "no modules in the graph of $root"
  ours=0
  while IFS= read -r m; do
    case $m in
      Agda.*) continue;;
      CA10E.*) f=clients/${m//.//}.agda;;
      *) f=src/${m//.//}.agda;;
    esac
    [ "$(grep OPTIONS "$f")" = '{-# OPTIONS --safe --cubical-compatible #-}' ] || fail "$root reaches $f, which has other options"
    ours=$((ours + 1))
  done < reached
  sed "s/^/$root /" reached >> closure
  echo "$root: accepted, reaches $ours modules of ours, all --safe --cubical-compatible, and $(($(wc -l < reached) - ours)) builtin ones"
done
if [ "${1:-}" = record ]; then cp closure "$here/ca10e/closure.txt"; fi
for root in "${roots[@]}"; do grep "^$root " "$here/ca10e/closure.txt" || true; done > recorded
diff recorded closure || fail "a root reaches other modules than closure.txt records"

count=0
for f in refused/CA10E/*.agda; do
  want=$(sed -n 's/^-- expect: //p' "$f"); why=$(sed -n 's/^-- because: //p' "$f")
  [ -n "$want" ] && [ -n "$why" ] || fail "$f doesn't say how it is refused"
  if out=$(agda "$f" 2>&1); then fail "$f is accepted"; fi
  grep -qF "[$want]" <<<"$out" && grep -qF -- "$why" <<<"$out" || fail "$f is refused, but not as it says: $out"
  # The accepted twin stands before the refused declaration, so the error must be in the last line of the file.
  grep -qF "$(basename "$f"):$(wc -l < "$f")." <<<"$out" || fail "$f is refused at another place: $out"
  count=$((count + 1))
done
echo "refused as expected: $count"
echo "ca10e: passed"
