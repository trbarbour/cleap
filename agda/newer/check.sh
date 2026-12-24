#!/usr/bin/env bash
# Step CA7 on Agda 2.9.0 (doc/reports/REPORT-CA7.md, section 5). Run by hand; it isn't part of the study's check or of CI.
#
#     agda/newer/check.sh
#
# The clients of the pinned check, the files that must be refused, and the new mode without Glue, all with the GHC and the
# Cubical library of the study's pin. It works on a copy.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
if [ -z "${CLEAP_AGDA_NEWER:-}" ]; then
  exec nix-shell --pure "$here/newer/toolchain.nix" --run "$(printf '%q' "$here/newer/check.sh")"
fi
fail() { echo "newer agda: $*" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp -r "$here/src" "$here/clients" "$here/test" "$tmp/"; cp -r "$here/newer/src" "$tmp/newer"
cp -r "$CUBICAL" "$tmp/cubical"; chmod -R u+w "$tmp/cubical"
cd "$tmp"
# Library 0.9 doesn't parse with Agda 2.9.0, which dropped the fixities of three primitives. The library's own fix, its
# commit c2d05f79, is made here.
sed -i -E 's/(primIMin +to )_∧_/\1infixr 20 _∧_/; s/(primIMax +to )_∨_/\1infixr 20 _∨_/; s/(primINeg +to )~_/\1infix 30 ~_/' \
  cubical/Cubical/Core/Primitives.agda
[ "$(grep -cE 'prim(IMin|IMax|INeg) +to infix' cubical/Cubical/Core/Primitives.agda)" = 3 ] || fail "the library's fix wasn't made"
export HOME="$tmp/home" AGDA_DIR="$tmp/agda-dir"; mkdir "$HOME" "$AGDA_DIR"
echo "$tmp/cubical/cubical.agda-lib" > "$AGDA_DIR/libraries"
printf 'name: newer\ninclude: src clients clients/main test/refused newer\ndepend: cubical-0.9\nflags: -W error\n' > newer.agda-lib
agda --version | head -1

for f in clients/PlainProof clients/WithEvidence newer/ErasedImportsNoGlue; do
  out=$(agda $f.agda 2>&1) || fail "$f is not accepted: $out"; echo "accepted: $f"
done
# The files of step CA7 that are refused, by the error alone: the wording of the messages has changed.
for f in newer/NoGlueImportsLibrary test/refused/{CrossedKeepsBranch,ErasedChoosesRoute,ErasedLawChoosesCode,MissingProof,OpenObservation,PlainImportsProof,RuntimeTransport,RuntimeUseOfFullOperation,WithoutErasure,WrongOperation,WrongTheorem}; do
  want=$(sed -n 's/^-- expect: //p' $f.agda)
  if out=$(agda $f.agda 2>&1); then fail "$f is accepted; expected $want"; fi
  grep -qF "[$want]" <<<"$out" || fail "$f is refused, but not with $want: $out"
  echo "refused: $f ($want)"
done
for f in clients/main/Main*.agda newer/Main*.agda; do
  if grep -q '^-- table:' "$f"; then continue; fi    # step CA8's clients are checked on the pin alone
  name=$(basename "$f" .agda); want=$(sed -n 's/^-- expect: //p' "$f")
  out=$(agda "$f" 2>&1) || fail "$f is not accepted: $out"
  if out=$(agda --compile --compile-dir="run-$name" "$f" 2>&1); then
    [ -z "$want" ] || fail "$name is compiled; expected $want"
    while read -r input answer; do
      out=$(printf '%s\n' "$input" | "run-$name/$name")
      [ "$out" = " $answer" ] || fail "$name answers '$out' to $input; expected ' $answer'"
    done < clients/expected.txt
    echo "client $name: accepted, compiled, and answered as expected"
  else
    [ -n "$want" ] && grep -qF "[$want]" <<<"$out" || fail "$name is not compiled: $out"
    echo "client $name: accepted, not compiled as expected ($want)"
  fi
done
