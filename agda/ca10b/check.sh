#!/usr/bin/env bash
# Step CA10B: the right-first search compiled and run, its proofs' imports, and faults put into it
# (doc/reports/REPORT-CA10B.md). Run by hand; the study's check covers the modules in agda/clients/CA10B and
# agda/test/refused/CA10B, and doesn't run this.
#
#     agda/ca10b/check.sh
#
# It uses the study's pinned toolchain and works on a copy.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_TOOLCHAIN:-}" ]; then
  exec nix-shell --pure "$here/toolchain.nix" --run "$(printf '%q ' "$here/ca10b/check.sh" "$@")"
fi
fail() { echo "ca10b: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/clients" "$here/ca10b" "$here/cleap-agda.agda-lib" "$tmp/"
rm -rf "$tmp"/{src,clients,ca10b}/_build "$tmp"/clients/_build
# The three parts run at the same time, each on a copy of its own.
mkdir "$tmp/clean" "$tmp/run"
for d in clean run; do cp -r "$tmp"/{src,clients,ca10b,cleap-agda.agda-lib} "$tmp/$d/"; done
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home"; mkdir "$HOME"
agda --version | head -1

# 1. The imports of each root, from Agda itself, however far away; and the options of each module of ours among them.
imports() (   # imports <directory> <module>
  cd "$1/clients"
  agda --dependency-graph="$1/graph.dot" "${2//.//}.agda" >"$1/log" 2>&1 || { cat "$1/log"; exit 1; }
  sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' "$1/graph.dot" | LC_ALL=C sort > "$1/reached"
  [ -s "$1/reached" ] || { echo "no modules in the graph"; exit 1; }
  while IFS= read -r m; do
    case $m in Agda.*) continue;; esac
    f=../src/${m//.//}.agda; [ -e "$f" ] || f=${m//.//}.agda
    [ "$(grep OPTIONS "$f")" = '{-# OPTIONS --safe --cubical-compatible #-}' ] || { echo "$m has other options"; exit 1; }
  done < "$1/reached"
  sed "s/^/$2 /" "$1/reached"
)
# An import that isn't recorded, put far below the reader, must be seen. Agda itself accepts it.
planted() {
  local dir=$tmp/planted
  mkdir "$dir"; cp -r "$tmp"/clean/{src,clients,cleap-agda.agda-lib} "$dir/"
  sed -i 's/^open import Kics\.Base$/&\nimport Agda.Builtin.IO/' "$dir/src/Kics/Bag.agda"
  imports "$dir" CA10B.Reader > "$dir/one" || fail "the planted import is refused by Agda: $(cat "$dir/one")"
  [ "$(grep '^CA10B\.Reader ' "$here/ca10b/imports.txt" | diff - "$dir/one" | grep '^[<>]')" = '> CA10B.Reader Agda.Builtin.IO' ] || fail "the planted import isn't noticed"
  echo "planted import: noticed"
}
roots() {
  local root
  for root in Reader Mirror Lazy Link Examples Controls; do
    imports "$tmp" "CA10B.$root" > "$tmp/one" || fail "CA10B.$root: $(cat "$tmp/one")"
    cat "$tmp/one" >> "$tmp/imports"
  done
  diff "$here/ca10b/imports.txt" "$tmp/imports" || fail "the proofs reach other modules than those in imports.txt"
  echo "imports: $(cut -d' ' -f1 "$tmp/imports" | uniq -c | awk '{printf "%s%s %s", s, $2, $1; s=", "}') modules, all in the core's mode"
}

# 2. Faults put into the provider. The reader must be refused for each, by a comparison of terms.
faulty() {   # faulty <name> <sed expression>
  local dir=$tmp/$1 out
  mkdir "$dir"; cp -r "$tmp"/clean/{src,clients,cleap-agda.agda-lib} "$dir/"
  sed -i "$2" "$dir/clients/CA10B/Provider.agda"
  [ "$(diff "$tmp/clean/clients/CA10B/Provider.agda" "$dir/clients/CA10B/Provider.agda" | grep -c '^>')" = 1 ] || fail "the fault '$1' was not put into the provider"
  (cd "$dir/clients" && agda CA10B/Provider.agda >/dev/null) || fail "the provider with the fault '$1' is refused by itself; the test shows nothing"
  if out=$(cd "$dir/clients" && agda CA10B/Reader.agda 2>&1); then fail "the reader accepts the fault '$1'"; fi
  grep -qF 'Reader.agda' <<<"$out" && grep -qF '[UnequalTerms]' <<<"$out" || fail "the fault '$1' is refused, but not as expected: $out"
  echo "fault $1: refused by the reader"
}
faults() {
  planted
  faulty left-first 's/^  join (\(.*r\)) (\(.*l\))$/  join (\2) (\1)/'
  faulty reversed-bits '/^  join/{s/true/other/;s/false/true/;s/other/false/}'
  faulty leaked-decision 's/((i , false) ∷ δ)/((i , false) ∷ (i , true) ∷ δ)/'
}

# 3. The compiled case. `expected.txt` has the input, the printed answer and the reports in the order in which they came.
compiled() {
  local out runs input answer reports got code
  cd "$tmp/run/ca10b"
  out=$(agda --compile --compile-dir="$tmp/out" Main.agda 2>&1) || fail "the driver is not compiled: $out"
  runs=0
  while IFS='|' read -r input answer reports; do
    got=$(printf '%s\n' "$input" | "$tmp/out/Main" 2>"$tmp/reports") || fail "the driver fails on $input"
    [ "$got" = "$answer" ] || fail "$input prints '$got'; expected '$answer'"
    [ "$(cat "$tmp/reports")" = "$reports" ] || fail "$input evaluates '$(cat "$tmp/reports")'; expected '$reports'"
    runs=$((runs + 1))
  done < <(grep -v '^#' expected.txt)
  [ "$runs" -gt 0 ] || fail "nothing was run"
  echo "compiled: $runs runs printed and evaluated what was expected"
  code=$tmp/out/MAlonzo/Code
  [ ! -e "$code/Cubical" ] && [ ! -e "$code/CA10B/Reader.hs" ] && [ ! -e "$code/CA10B/Link.hs" ] || fail "a proof about the reader is compiled"
}

roots & a=$!
faults & b=$!
compiled & c=$!
bad=0
for p in "$a" "$b" "$c"; do wait "$p" || bad=1; done
[ "$bad" = 0 ] || fail "a part failed"
echo "ca10b: passed"
