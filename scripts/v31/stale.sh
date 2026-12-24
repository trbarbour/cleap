#!/usr/bin/env bash
# Stale evidence across imports (doc/TASK-LEAN-AFTER-476.md, V31 item 3; results in doc/reports/REPORT-V31.md).
#
# A unit and its evidence are two modules. The unit is changed and compiled again, and the module with the evidence is
# not, as a build tool with a wrong record of what has changed would leave it. Lean's `import` doesn't check a theorem
# again, so the theorem is in scope with the type that the changed unit asks for, whether or not it still holds.
#
# By hand, after `lake build Cleap.Bridge.V31Tests`, from the repository's root:
#
#     bash scripts/v31/stale.sh
#
# It works in a directory of its own, and leaves the repository as it is.
set -euo pipefail
cd "$(dirname "$0")/../.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
export LEAN_PATH="$(lake env printenv LEAN_PATH):$dir"

compile() { (cd "$dir" && lean -o "$dir/$1.olean" "$dir/$1.lean"); }

# The unit, with an edit: what is replaced, and by what.
unit() {
  cat > "$dir/V31StaleUnit.lean" <<LEAN
import Cleap.Bridge.V31Tests
open Lean Meta Cleap.Bridge.V26Tests
run_meta declare (← Cleap.Bridge.V30Tests.edited [] [$1])
LEAN
  compile V31StaleUnit
}

cat > "$dir/V31StaleEvidence.lean" <<'LEAN'
import V31StaleUnit
run_meta Cleap.Bridge.V26Tests.proveUnit Cleap.Bridge.V26Tests.sameUnit
LEAN

cat > "$dir/V31StaleClient.lean" <<'LEAN'
import V31StaleEvidence
open Lean Meta Cleap.Bridge
run_meta do
  let u := V26Tests.sameUnit
  -- the data as the evidence has it, read from the terms under the unit's names
  let value (n : Name) : MetaM Expr := do
    let .defnInfo ci ← getConstInfo n | throwError "no definition"
    return ci.value
  let some term := V27Write.unquoteTm (← value (V31Check.termOf u)) | throwError "no term"
  V31Tests.table "answers" u { term, ops := ← value (V31Check.tableOf u) }
LEAN

unit ''
compile V31StaleEvidence
echo "== the unit that the evidence was made for"
compile V31StaleClient

while IFS='|' read -r what edit; do
  unit "$edit"
  echo "== $what, and the old evidence"
  compile V31StaleClient
done <<'EDITS'
the level twice|⟨3, "n + 1 => fun s p x => same.G", "n + 1 => fun s p x =>\n let _r := same.G (fun s p t => same.L n s p t) (n + 1) s p x\n same.G"⟩
nil gives nothing|⟨2, ".nil => .nil", ".nil => .cut"⟩
another site|⟨2, "site 1 s", "site 3 s"⟩
two calls at one site|⟨2, "site 0 s", "site 1 s"⟩
EDITS
