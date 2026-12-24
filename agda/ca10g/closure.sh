#!/usr/bin/env bash
# Step CA10G: what its three modules rest on. Run in the pinned environment, from anywhere:
#   nix-shell --pure agda/toolchain.nix --run agda/ca10g/closure.sh
# It works on a copy in which the Cubical work is absent. Agda says which modules each root reaches, however far away.
# Each of ours must have the core's options and no others, and each of Agda's must be in the list below. The four files that
# must be refused are checked by agda/scripts/check.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail() { echo "$*" >&2; exit 1; }
unset AGDA_DIR AGDA_EXEC_OPTIONS
export HOME="$tmp/home" LANG=C.UTF-8; mkdir "$HOME"
cp -r "$here/src" "$here/clients" "$here/cleap-agda.agda-lib" "$tmp/"
cd "$tmp"
find . -name _build -prune -exec rm -r {} +
rm -r src/Univalence src/Smoke.agda
# No library but the project's own two directories, so the Cubical library is out of reach too.
printf 'name: core\ninclude: src clients\nflags: --safe -W error\n' > cleap-agda.agda-lib
allowed='^Agda\.(Primitive|Builtin\.(Bool|Char|Equality|Float|Int|List|Maybe|Nat|Reflection|Sigma|String|Unit|Word))$'

# closure <root>: prints the modules that it reaches, and fails if one of them isn't allowed.
closure() (
  agda --dependency-graph=graph.dot "$1" >agda.txt 2>&1 || { cat agda.txt; exit 1; }
  sed -n 's/^ *m[0-9]*\[label="\([^"]*\)".*/\1/p' graph.dot | LC_ALL=C sort > names.txt
  [ -s names.txt ] || { echo "no modules in the graph"; exit 1; }
  while IFS= read -r m; do
    case $m in
      Agda.*) [[ $m =~ $allowed ]] || { echo "$m isn't allowed"; exit 1; };;
      *) f=src/${m//.//}.agda; [ -e "$f" ] || f=clients/${m//.//}.agda; [ -e "$f" ] || { echo "$m has no source here"; exit 1; }
         [ "$(grep 'OPTIONS' "$f")" = '{-# OPTIONS --safe --cubical-compatible #-}' ] || { echo "$f has other options"; exit 1; };;
    esac
  done < names.txt
  cat names.txt
)
for root in Sequence Tagged Cases; do
  out=$(closure "clients/CA10G/$root.agda") || fail "$root: $out"
  echo "CA10G.$root reaches $(wc -l <<<"$out") modules: $(tr '\n' ' ' <<<"$out")"
done
# A forbidden dependency far below is noticed: one that Agda itself accepts.
sed -i 's/^open import Kics\.Bag$/&\nimport Agda.Builtin.IO/' src/Link/States.agda
if out=$(closure clients/CA10G/Sequence.agda); then fail "an indirect import isn't noticed"; fi
grep -qx "Agda.Builtin.IO isn't allowed" <<<"$out" || fail "an indirect import is refused, but not for itself: $out"
echo "an indirect import of Agda.Builtin.IO is refused"
