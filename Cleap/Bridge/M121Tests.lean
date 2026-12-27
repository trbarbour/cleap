import Cleap.Bridge.M121Client
import Cleap.Bridge.M121Long
import Cleap.Bridge.M19Confirm

/-!
# Cleap.Bridge.M121Tests: long derivations checked by the kernel, and a short one through the public command (step M121)

doc/TASK-LEAN-AFTER-976.md M121; doc/reports/REPORT-M121.md. Days, exams, slots and lines are counted from 0.
-/

open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round
open Cleap.Bridge.M121Client Cleap.Bridge.M121Long

namespace Cleap.Bridge.M121Tests

/-! ## Batches -/

/-- The demand in `bakery`, the innermost unknown first. -/
def ten : List Nat := [40, 50, 61, 37, 71, 47, 52, 66, 43, 58]

/-- 49 batches are needed, and 525 pieces are fewer than 48 · 12: without rounding there is no contradiction. -/
theorem fractions : (ten.map (whole 12)).sum = 49 ∧ ten.sum = 525 ∧ 525 < 48 * 12 := by decide

/- **Through the public command**, with the derivation given by a function. -/
/--
info: #logic_neg_confirm Cleap.Bridge.M121Client.bakery: Cleap.Bridge.M121Client.bakery.closed: there is no result at this input
evidence: M19Cert.Evidence.guards (baked 12 ten 48)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 48)) runBakery) by (.guards (baked 12 ten 48)) as closed
/- **With one batch more there is a plan**, and the same lines end in a row that can hold. -/
/--
error: #logic_neg_confirm: this evidence is refused: every line follows, and the end isn't a contradiction: the row says 0 ≤ 0 where every unknown is 0, which is no contradiction
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (bakery.replyAny (Request.any (bakery.input 49)) runBakery) by (.guards (baked 12 ten 49)) as open_

/-- Eight weeks of demand, between 37 and 65 pieces. -/
def weeks : List Nat := (List.range 56).map fun i => 37 + i * 17 % 29

/-- **57 lines, accepted by the kernel** where the oven has one batch too few, and refused where it has enough. -/
theorem weeks_checked : (weeks.map (whole 12)).sum = 265 ∧ check 56 (batches 12 weeks 264) (baked 12 weeks 264) = none ∧
    check 56 (batches 12 weeks 265) (baked 12 weeks 265) = some (.last (.holds 0)) := by decide +kernel

/-- So there is no plan. -/
theorem weeks_none (y : List Nat) : ¬ Cleap.Bridge.LeastPoint.Sol (batches 12 weeks 264) y := check_sound weeks_checked.2.1

/-! ## Exams -/

/-- **Seven exams in six slots: 61 lines, accepted by the kernel.** -/
theorem seven_checked : check 42 (exams 6) (placed 6) = none := by decide +kernel
theorem seven_none (y : List Nat) : ¬ Cleap.Bridge.LeastPoint.Sol (exams 6) y := check_sound seven_checked

/-- The general form gives the right request in the small sizes too, and the number of lines. -/
theorem small_checked : ∀ s ∈ [2, 3, 4], check ((s + 1) * s) (exams s) (placed s) = none := by decide +kernel
theorem lengths : (baked 12 weeks 264).lines.length = 57 ∧ (placed 6).lines.length = 61 := ⟨baked_lines .., placed_lines 6⟩

/-- Without the last clash of the last slot, two exams can share it. The derivation then names a guard that isn't there. -/
theorem clash_needed : check 12 (exams 3).dropLast (placed 3) ≠ none ∧
    (exams 3).dropLast.all (fun g => ((g.cs.zip [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1]).map fun p => p.1 * p.2).sum + g.k ≤ 0) = true := by decide +kernel

/--
info: 'Cleap.Bridge.M121Tests.weeks_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms weeks_none
/--
info: 'Cleap.Bridge.M121Tests.seven_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms seven_none
/--
info: 'Cleap.Bridge.M121Long.baked_lines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms baked_lines
/--
info: 'Cleap.Bridge.M121Long.placed_lines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms placed_lines

end Cleap.Bridge.M121Tests
