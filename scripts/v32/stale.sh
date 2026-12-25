#!/usr/bin/env bash
# A theorem of a stale module names the right unit and is about the wrong one (doc/TASK-LEAN-PARALLEL-478.md, V32 item
# 3; results in doc/reports/REPORT-V32.md, section 4). By hand, after `lake build`, from the repository's root:
#
#     scripts/v32/stale.sh
#
# Three modules in a scratch directory: a lifted unit, its evidence, and a client. Each round compiles the unit's module
# anew and leaves the evidence as it was compiled the first time. Lean loads the two without a word: only Lake would
# compile the second again. The client asks what the theorem names, what production says, and whether the kernel
# takes the theorem's proof again for the unit as it is now. The answers are compared with those written here.
set -euo pipefail
cd "$(dirname "$0")/../.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
root=$PWD
path="$dir:$root/.lake/build/lib/lean"

unit() { # the two arms of the step
  cat > "$dir/V32StaleUnit.lean" <<LEAN
import Cleap.Tests.RegressCore
namespace V32Stale
@[logic] def pick {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | $3 :: as => match p $3 with
    | true => $1
    | false => $2
end V32Stale
LEAN
}
cat > "$dir/V32StaleProof.lean" <<'LEAN'
import V32StaleUnit
import Cleap.Bridge.V23Class
#logic_occurrences V32Stale.pick
LEAN
cat > "$dir/V32StaleClient.lean" <<'LEAN'
import V32StaleProof
import Cleap.Bridge.V24Checker
import Cleap.Bridge.V32Inspect
open Lean Meta Cleap.Bridge.V32Inspect

def pick : Manifest where
  unit := `V32Stale.pick
  fuel := `V32Stale.pick.L
  level := `V32Stale.pick.G
  matcher := `V32Stale.pick.M1.L
  table := `V32Stale.pick.occOps
  term := `V32Stale.pick.occTerm
  thm := `V32Stale.pick.occObl
  home := `V32StaleUnit
  proofs := `V32StaleProof

/-- Whether the kernel takes the declaration's own proof, under another name, as things are now. -/
def again (n : Name) : MetaM Bool := withoutModifyingEnv do
  let .thmInfo v ← getConstInfo n | throwError "no theorem"
  try
    withOptions (Elab.async.set · false) <| (addDecl (.thmDecl { v with name := n.str "again" }) : CoreM Unit)
    return true
  catch _ => return false

#eval show MetaM Unit from do
  let production ← match ← Cleap.Meta.PairGen.checkedUnit pick.level with
    | .proved _ => pure "proved"
    | .withheld why => pure s!"withheld: {why.takeWhile (· != '\n')}"
    | .none => pure "no checker"
  IO.println s!"names: {(inspect (← getEnv) (pick :: units) pick).text}; production: {production}; the kernel takes its \
    lemma again: {← again `V32Stale.pick.occUnit}"
LEAN

compile() { (cd "$dir" && LEAN_PATH="$path" lean -o "$1.olean" "$1.lean" > "$dir/$1.log" 2>&1) || { cat "$dir/$1.log" >&2; exit 1; }; }
ask() { (cd "$dir" && LEAN_PATH="$path" lean V32StaleClient.lean); }
check() { # what, expected, found
  echo "$1"; echo "  $3"
  if [ "$2" != "$3" ]; then echo "  expected: $2" >&2; exit 1; fi
}

unit 'a :: pick p as' 'pick p as' a
compile V32StaleUnit; compile V32StaleProof
check "as compiled" \
  'names: named; production: proved; the kernel takes its lemma again: true' "$(ask)"

unit 'b :: pick p as' 'pick p as' b; compile V32StaleUnit
check "the unit compiled anew, with another name for a variable" \
  'names: named; production: proved; the kernel takes its lemma again: true' "$(ask)"

unit 'pick p as' 'a :: pick p as' a; compile V32StaleUnit
check "the unit compiled anew with its arms exchanged" \
  'names: named; production: withheld: `V32Stale.pick.occTerm` is not its term; the kernel takes its lemma again: false' "$(ask)"
echo "stale: 3 rounds as expected"
