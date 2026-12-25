#!/usr/bin/env bash
# Step V35: default transparency at the first affected read, tried on a disposable copy. Nothing here is a proposal for
# landing. Run it from the repository's root after `lake build`; each trial takes about 3 minutes.
#   scripts/v35/trial.sh DIR [TRIAL...]     DIR is made, with a copy of the sources and the build, and removed
# For each trial the copy has one read run at default transparency. The matrix is asked there from the root, and again
# after a first question that fails, among hidden names and beside another instance: both have to be the same. A wrong
# case that is accepted is an error. Printed is where the matrix parts from this tree's.
set -euo pipefail
root=$(pwd -P) copy=$(realpath -m "$1"); shift
case $copy/ in "$root"/*) echo "$copy is inside the repository"; exit 1 ;; esac
[ ! -e "$copy" ] || { echo "$copy is there already"; exit 1; }
trap 'rm -rf "$copy"' EXIT
mkdir -p "$copy"
tar cf - --exclude=.git --exclude=agda . | tar xf - -C "$copy"

ask() { # in the current directory
  cat > "$copy/Ask.lean" <<'EOF'
import Cleap.Bridge.V35Reads
open Cleap.Bridge.V35Reads
#eval show Lean.MetaM Unit from do IO.println (shown (← matrix))
EOF
  cat > "$copy/Again.lean" <<'EOF'
import Cleap.Bridge.V35Reads
open Cleap.Bridge.V35Reads
namespace Hiding
def Cleap.Bridge.V35Unit.honest.G : Nat := 0
attribute [local instance 100000] Cleap.Bridge.V35Unit.choosesTwice
#eval failing
#eval show Lean.MetaM Unit from do IO.println (shown (← matrix))
end Hiding
EOF
  # each row after its transparency
  rows() { lake env lean "$1" | awk '/^[^ ]/ { t = $0; next } { print t ":" $0 }'; }
  rows "$copy/Ask.lean" > "$1"
  [ "$(wc -l < "$1")" = 42 ] || { cat "$1"; echo "not 42 rows"; exit 1; }
  rows "$copy/Again.lean" | diff "$1" -
}
(cd "$root"; ask "$copy/before.txt")

trial() { # name, file, the read, the same at default transparency; each has to be there once
  python3 -I - "$copy/$2" "$3" "$4" <<'EOF'
import sys
path, old, new = sys.argv[1:]
text = open(path, encoding="utf-8").read()
assert text.count(old) == 1, f"{text.count(old)} places in {path}"
open(path, "w", encoding="utf-8").write(text.replace(old, new))
EOF
  (cd "$copy"; lake build Cleap.Bridge.V35Reads > build.log 2>&1 || { tail -20 build.log; exit 1; }; ask after.txt)
  echo "== $1: rows that change"
  diff --unchanged-line-format= --old-line-format='- %L' --new-line-format='+ %L' "$copy/before.txt" "$copy/after.txt" || true
  cp "$root/$2" "$copy/$2"
}
for t in "${@:-lemma types}"; do for t in $t; do case $t in
  lemma) trial "the class's lemma (V24Checker.UnitClass.obligation)" Cleap/Bridge/V24Checker.lean \
    'try check said; isDefEq said p catch' 'try check said; withTransparency .default (isDefEq said p) catch' ;;
  types) trial "the level's type (V24Decide.misfit?)" Cleap/Bridge/V24Decide.lean \
    '(← isDefEq ci.type (mkConst ``LevelTy))' '(← withTransparency .default (isDefEq ci.type (mkConst ``LevelTy)))' ;;
  *) echo "no trial $t"; exit 1 ;;
esac; done; done
