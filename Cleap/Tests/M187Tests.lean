import Cleap.Bridge.M187Enough

/-!
# Cleap.Tests.M187Tests: what one sum of rows finds, and what it can't (step M187)

doc/TASK-LEAN-AFTER-1379.md M187; doc/reports/REPORT-M187.md. The kernel checks each statement about a list of rows here.
-/

namespace Cleap.Tests.M187Tests

open Cleap.Bridge.M23Round (check Line)
open Cleap.Bridge.M25Box (Row Holds)
open Cleap.Bridge.M29Range (consOf consOf_holds)
open Cleap.Bridge.M160Replay (Wide)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M173Refute (oneSum seen)
open Cleap.Bridge.M187Enough

/-! ## A client: rows with a contradiction in fractions -/

/-- `x + y ≤ 3`, `4 ≤ x` + `y`, over two unknowns. -/
def full : List Row := [([1, 1], -3), ([-1, -1], 4)]

theorem full_wide : Wide 2 full := by decide

/-- The limit of the experiments is above `2 ^ 4 - 1`, so the answer settles it for fractions. -/
theorem full_against : Against full := oneSum_against full_wide (pivots := 1000) (by decide +kernel)

/-- And the other way round: what is known of the rows says that there is an answer, without running the search. -/
example : (oneSum 1000 2 full).isSome = true := oneSum_complete full_wide (by decide) full_against

/-- **With 1,000 steps, the usual limit, nothing is missed for up to nine unknowns and rows together.** -/
theorem usual {n : Nat} {rows : List Row} (hw : Wide n rows) (h : n + rows.length ≤ 9) : (oneSum 1000 n rows).isSome = true ↔ Against rows :=
  oneSum_iff hw (Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (by decide))

/-! ## A contradiction in whole numbers only -/

/-- `2 · x ≤ 1` and `1 ≤ 2 · x`: a half satisfies both. -/
def half : List Row := [([2], -1), ([-2], 1)]

theorem half_wide : Wide 1 half := by decide

/-- A half, as 1 of 2. -/
theorem half_holds : ¬ Against half := fun a => a (fun _ => 1) 2 (by decide) (fun _ => by decide) (by decide)

/-- **No limit helps**: one sum never has it. -/
theorem half_never (pivots : Nat) : oneSum pivots 1 half = none := by
  cases h : oneSum pivots 1 half with
  | none => rfl
  | some _ => exact absurd (oneSum_against half_wide (by rw [h]; rfl)) half_holds

/-- But no whole number satisfies the rows. A division is needed: `x ≤ 0`, and twice this with the second row is `1 ≤ 0`. -/
theorem half_none (y : List Nat) : ¬ Holds half y := fun hy =>
  Cleap.Bridge.M23Round.check_sound (n := 1) (D := ⟨[⟨.div 2 (.row 0), ([1], 0)⟩, ⟨.sum [(2, .line 0), (1, .row 1)], ([0], 1)⟩], .line 1⟩) (by decide) (consOf_holds.mpr hy)

/-! ## A corner that misses the solutions -/

/-- `3 ≤ 2 · x`. The search ends where `x` is three halves. -/
def corner : List Row := [([-2], 3)]

/-- **There is a solution, and the corner isn't one.** So no answer here means that fractions satisfy the rows. It gives no whole numbers. -/
theorem corner_missed : Holds corner [2] ∧ oneSum 1000 1 corner = none ∧
    (match (Cleap.Bridge.M30Bound.start 1 (opening corner).facts).settle 1000 with | (.reached t, _) => t.corner 1 == none | _ => false) = true := by
  exact ⟨fun r hr => by cases List.mem_singleton.mp hr; decide, by decide +kernel, by decide +kernel⟩

/-! ## A limit that is too small -/

/-- `full` needs a step, so with none there is no answer although fractions don't satisfy the rows. -/
theorem full_stopped : oneSum 0 2 full = none ∧ Against full := ⟨by decide +kernel, full_against⟩

/-- A premise that can't go: a row without a coefficient for each unknown is refused by the check, whatever it says. -/
theorem narrow : oneSum 1000 1 [([], 1)] = none ∧ Against [([], 1)] := ⟨by decide +kernel, fun _ h hh _ hr => by
  have := hr ([], 1) (.head _)
  have : 1 * h + 0 ≤ 0 := this
  omega⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M187Enough.Run.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M187Enough.Run.short

/-- info: 'Cleap.Bridge.M187Enough.oneSum_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M187Enough.oneSum_iff

/-- info: 'Cleap.Bridge.M187Enough.againstDec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M187Enough.againstDec

end Cleap.Tests.M187Tests
