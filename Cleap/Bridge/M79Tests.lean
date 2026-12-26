import Cleap.Bridge.M62Tests
import Cleap.Bridge.M79Fresh

/-!
# Cleap.Bridge.M79Tests: a larger box without what the smaller one has cleared (step M79)

doc/TASK-LEAN-AFTER-754.md M79; doc/reports/REPORT-M79.md. The kernel runs both searches and the check on the term here. `scripts/m79` has the measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M21Point (box walk Boxed Within)
open Cleap.Bridge.M34Tests (rowsOf stalled)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M40Tests (near shown)
open Cleap.Bridge.M62Choose (follow)
open Cleap.Bridge.M62Tests (sides)
open Cleap.Bridge.M79Fresh

namespace Cleap.Bridge.M79Tests

/-! ## Repeated numbers, and a budget that ends just before the solution -/

/-- **Two of 30 units went to numbers tried before.** Both searches find the same. -/
theorem repeated :
    boxes sides 200 4 (rowsOf 4 near) = (.numbers [4, 6, 0, 1], ⟨0, 0, 30⟩) ∧ boxesNew sides 200 4 (rowsOf 4 near) = (.numbers [4, 6, 0, 1], ⟨0, 0, 28⟩) := by
  decide +kernel

/-- **With 28 or 29 units the old boxes stop just before the solution, and the new ones reach it.** With 27 neither does, and nothing is claimed. -/
theorem cut :
    [27, 28, 29, 30].map (fun w => ((boxes sides w 4 (rowsOf 4 near)).1, (boxesNew sides w 4 (rowsOf 4 near)).1)) =
      [(.spent, .spent), (.spent, .numbers [4, 6, 0, 1]), (.spent, .numbers [4, 6, 0, 1]), (.numbers [4, 6, 0, 1], .numbers [4, 6, 0, 1])] := by decide +kernel

/-- In a plan, with nothing left for `dive`. -/
theorem cut_plan :
    (follow { total := 28 } sides 28 (.boxes 200) 4 (rowsOf 4 near)).proposal = .spent ∧
    followNew { total := 28 } sides 28 (.boxes 200) 4 (rowsOf 4 near) = ⟨.numbers [4, 6, 0, 1], some .boxes, ⟨0, 0, 28⟩, {}⟩ := by decide +kernel

/-- The numbers are a result of the original term. -/
theorem near_result : ∃ v, Total v ∧ Derives .nil (query 4 near) v := followNew_sound (b := {}) (sides := sides) (plan := .boxes 28) (by decide +kernel)

/-! ## At the edge of a cleared box -/

/-- `x = 0` and `x + y ≥ k`: the least solution is `[0, k]`. -/
def edge (k : Int) : Guards := [([1, 0], 0), ([-1, -1], k)]

/-- **The first number after a cleared box and the last one in a new box are both found**, with 0 for the first unknown, which was tried in the box before. -/
theorem edges :
    ring 7 3 2 (rowsOf 2 (edge 4)) 2 = .found [0, 4] 0 ∧ ring 7 3 2 (rowsOf 2 (edge 7)) 2 = .found [0, 7] 0 ∧ ring 7 3 2 (rowsOf 2 (edge 8)) 2 = .empty 2 := by
  decide +kernel

/-- **A tempting exclusion is wrong**: whoever leaves out all numbers of the first unknown that were tried before loses `[0, 4]`. -/
theorem first_unknown_only :
    walk (box 7 1) (rowsOf 2 (edge 4)) 4 4 200 = .empty 196 ∧ Sol (rowsOf 2 (edge 4)) [0, 4] := by
  refine ⟨by decide +kernel, ?_⟩
  exact List.all_eq_true.mp (show (rowsOf 2 (edge 4)).all (Con.holds · [0, 4]) = true by decide +kernel)

/-- **The smaller box must have been cleared.** `[0, 1]` is a solution up to 1. The box finds it, and the ring, asked in the wrong place, another one. -/
theorem not_cleared :
    box 3 2 (rowsOf 2 (edge 1)) 200 = .found [0, 1] 198 ∧ ring 3 1 2 (rowsOf 2 (edge 1)) 200 = .found [0, 2] 198 ∧ ¬ Cleared 1 2 (rowsOf 2 (edge 1)) := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => h [0, 1] rfl (fun x hx => ?_) ?_⟩
  · cases hx with
    | head => exact Nat.zero_le _
    | tail _ hx => cases hx with
      | head => exact Nat.le_refl _
      | tail _ hx => cases hx
  · exact List.all_eq_true.mp (show (rowsOf 2 (edge 1)).all (Con.holds · [0, 1]) = true by decide +kernel)

/-! ## A tested point and a skipped one -/

/-- `2x ≤ 1` and `2x ≥ 1`: no whole number, and no number is ever tested. **The limits alone leave nothing out**, with one unknown. -/
theorem nothing_tested : box 3 1 [⟨1, [2], -1⟩, ⟨2, [-2], 1⟩] 0 = .empty 0 := by decide +kernel

/-- The same with a second unknown: `2x = 2y + 1`. The old boxes up to 3 pay for four numbers `x`, the new ones for three. No pair is tested. -/
def odd : Guards := [([2, -2], -1), ([-2, 2], 1)]

theorem odd_ended :
    boxes [0, 1, 3] 200 2 (rowsOf 2 odd) = (.ended, ⟨0, 0, 4⟩) ∧ boxesNew [0, 1, 3] 200 2 (rowsOf 2 odd) = (.ended, ⟨0, 0, 3⟩) := by decide +kernel

/-- Without unknowns there is one point, and it costs nothing. Here the old boxes test it for each side. -/
theorem no_unknowns : boxes [0, 1, 3] 0 0 [⟨1, [], 1⟩] = (.ended, {}) ∧ boxesNew [0, 1, 3] 0 0 [⟨1, [], 1⟩] = (.ended, {}) := by decide +kernel

/-! ## Requests without a result -/

/-- **"Open" is all that is said.** Without a unit for the boxes that means a budget that ran out, otherwise an end of both searches. -/
theorem inconsistent :
    [0, 20, 200].map (fun k => shown (proposer {} sides (.boxes k)) 2 stalled) = [.open true, .open false, .open false] ∧
    ∀ (b : Cleap.Bridge.M62Choose.Budget) (sides : List Nat) (plan : Cleap.Bridge.M62Choose.Plan),
      (recoverAny (proposer b sides plan) .nil (query 2 stalled)).isFound = false :=
  ⟨by decide +kernel, fun _ _ _ => followNew_excl M34Tests.stalled_excl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M79Fresh.last_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last_box
/-- info: 'Cleap.Bridge.M79Fresh.ring_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ring_says
/-- info: 'Cleap.Bridge.M79Fresh.sweepNew_says' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sweepNew_says
/-- info: 'Cleap.Bridge.M79Fresh.boxesNew_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms boxesNew_same
/-- info: 'Cleap.Bridge.M79Fresh.followNew_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms followNew_cost
/-- info: 'Cleap.Bridge.M79Fresh.followNew_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms followNew_sound

end Cleap.Bridge.M79Tests
