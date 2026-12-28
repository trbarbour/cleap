import Cleap.Bridge.M115Parts

/-!
# Cleap.Bridge.M147Wanted: a requested value that is written as a number isn't counted (step M147, a study)

doc/TASK-LEAN-AFTER-1147.md M147; doc/reports/REPORT-M147.md. A client writes `Request.value input (.ofNat n)`, and Lean proves that the value is total. Until this step it did so by `rfl`, going
through `n` successors before any command saw the request, and failed at 10,000. Since Tim's decision of 27 December 2026 the default tries `NegTable.isTotal_ofNat` first: a number is total, whatever it is. This module covers the values that contain a number without being one.

* `isTotal_part`: the test of a value from the smaller test of its parts (step M115): **the bridge from the numeric test to the value itself**.
* `total_value`: the proof for `Request.value`, found from how the value is written. What isn't written as a number is evaluated as before, so nothing is accepted that was refused.

**No command and no request uses this module by default.**
-/

namespace Cleap.Bridge.M147Wanted

open Lean Meta Elab
open Cleap.Source (Ty Val)
open Cleap.Bridge.NegTable (isTotal isTotal_iff)
open Cleap.Bridge.M115Parts (Part)

/-- **The smaller test is enough.** -/
theorem isTotal_part {a : Ty} {v : Val a} (p : Part v) (h : p.test = true) : isTotal v = true := (isTotal_iff v).mpr (p.test_iff.mp h)

/-- And it refuses nothing that is total. -/
theorem part_isTotal {a : Ty} {v : Val a} (p : Part v) : p.test = isTotal v := Bool.eq_iff_iff.mpr (p.test_iff.trans (isTotal_iff v).symm)

/-- The proof of `isTotal v = true` for `v`, or `none` if the test of what isn't written as a number isn't `true`. -/
def proof? (v : Expr) : MetaM (Option Expr) := do
  let p := (← M115Parts.part M115Parts.levels v).parts
  let yes := mkConst ``true
  let test ← mkAppM ``Part.test #[p]
  unless ← withTransparency .default (isDefEq test yes) do return none
  return some (← mkAppM ``isTotal_part #[p, ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq test yes)])

/-- Closes `isTotal v = true`. -/
elab "total_value" : tactic => Tactic.withMainContext do
  let goal ← instantiateMVars (← Tactic.getMainTarget)
  let some (_, l, _) := goal.eq? | throwError "total_value: not a test of a value: {goal}"
  let .app (.app (.const ``isTotal _) _) v := l | throwError "total_value: not a test of a value: {goal}"
  match ← proof? v with
  | some h => Tactic.closeMainGoalUsing `total_value fun _ _ => return h
  | none => throwError "total_value: this value isn't defined throughout: {v}"

end Cleap.Bridge.M147Wanted
