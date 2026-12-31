import Cleap.Tests.REP176Cross
import Cleap.Tests.REP188First
import Cleap.Tests.REP188Rest

/-!
# Cleap.Tests.REP188Region: the second large region needs 1,366 tails (step REP188)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP188.md. Step REP142's list has 1,988 tails. In step REP163's region against the
second control 605 of them stay, and 1,383 may be exchanged.

* **`region_bound`**: a full list with these 605 tails has 1,971 or more. So the region needs 1,366; step REP163's program said 1,365.
  `region_reached`: the known list is one of these.
* **`shorter`**: what a shorter list with these 605 tails would be.
* Controls. `wrong_weight`: a weight that is too large, and the walk refuses. `left_out`: without the case where all four tails are there, a list
  is in none of the others.
-/

namespace Cleap.Tests.REP188

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163
open REP142Best (tails)
open Cleap.Tests.REP176 (all_nil all_cons of_inOrder)

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- **The one walk for all cases.** -/
theorem walked : pass usual 7 [] (start table fields) (masks frozen 524287 named) = all + 1 :=
  (pass_parts root_fine (Nat.eq_of_beq_eq_true root_sum) (Nat.eq_of_beq_eq_true part0) (Nat.eq_of_beq_eq_true part1)
    (Nat.eq_of_beq_eq_true part2) (Nat.eq_of_beq_eq_true part3) (Nat.eq_of_beq_eq_true part4) (Nat.eq_of_beq_eq_true part5)
    (Nat.eq_of_beq_eq_true part6)).trans (Nat.eq_of_beq_eq_true (by decide +kernel))

theorem room (i : Nat) : lane i usual ≤ 524287 := by
  match i with
  | 0 => decide +kernel
  | i + 1 =>
    have e : usual / Wide = lanes 65535 8 := by decide +kernel
    show lane i (usual / Wide) ≤ _
    exact e ▸ Nat.le_trans (lane_lanes (by decide)) (by decide)

theorem apart : named.all (fun p => !decide (p.1 ∈ frozen)) = true := by decide +kernel

/-- What a case says: a full list with the frozen tails and with `stay`, and without `omit_`, has 1,971 tails or more. -/
def Bound (omit_ stay : List (List (Fin 7))) : Prop :=
  ∀ {ws : List (List (Fin 7))}, Full ws → (∀ w ∈ frozen, w ∈ ws) → (∀ w ∈ stay, w ∈ ws) → (∀ w ∈ omit_, w ∉ ws) → 1971 ≤ ws.length

theorem case0 : Bound [[4, 3, 2]] [] :=
  shared_least walked room apart 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case1 : Bound [[4, 2, 0, 1, 5]] [[4, 3, 2]] :=
  shared_least walked room apart 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case2 : Bound [[2, 1, 6, 5, 4, 3]] [[4, 3, 2], [4, 2, 0, 1, 5]] :=
  shared_least walked room apart 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case3 : Bound [[3, 1, 6, 5, 4, 2]] [[4, 3, 2], [4, 2, 0, 1, 5], [2, 1, 6, 5, 4, 3]] :=
  shared_least walked room apart 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem case4 : Bound [] [[4, 3, 2], [4, 2, 0, 1, 5], [2, 1, 6, 5, 4, 3], [3, 1, 6, 5, 4, 2]] :=
  shared_least walked room apart 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The bound for the second region**: 605 tails that stay, and 1,366 more. Four tails are there or not, one after the other. -/
theorem region_bound {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1971 ≤ ws.length := by
  by_cases h₀ : ([4, 3, 2] : List (Fin 7)) ∈ ws
  · by_cases h₁ : ([4, 2, 0, 1, 5] : List (Fin 7)) ∈ ws
    · by_cases h₂ : ([2, 1, 6, 5, 4, 3] : List (Fin 7)) ∈ ws
      · by_cases h₃ : ([3, 1, 6, 5, 4, 2] : List (Fin 7)) ∈ ws
        · exact case4 h kept (all_cons h₀ (all_cons h₁ (all_cons h₂ (all_cons h₃ all_nil)))) all_nil
        · exact case3 h kept (all_cons h₀ (all_cons h₁ (all_cons h₂ all_nil))) (all_cons h₃ all_nil)
      · exact case2 h kept (all_cons h₀ (all_cons h₁ all_nil)) (all_cons h₂ all_nil)
    · exact case1 h kept (all_cons h₀ all_nil) (all_cons h₁ all_nil)
  · exact case0 h kept all_nil (all_cons h₀ all_nil)

/-- **Step REP142's list has the tails that stay**: 605 of its 1,988, so the region has 1,383. -/
theorem region_reached : Full tails ∧ (∀ w ∈ frozen, w ∈ tails) ∧ frozen.length = 605 ∧ tails.length = 1988 :=
  ⟨tails_full, of_inOrder (by decide +kernel), by decide +kernel, REP142Best.length⟩

/-- **All that is known of a shorter list in the region.** The other two facts are step REP163's, for any shorter list. -/
theorem shorter {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (short : ws.length < 1988) :
    1971 ≤ ws.length ∧ (∃ w ∈ Stay.stay, w ∉ ws) ∧ 14 ≤ (gone (plain tails) (plain ws)).length :=
  ⟨region_bound h kept, leaves h short⟩

/-! ## Controls -/

/-- The weights with 3 more for one demand of the second case: the field 2, asked with the tail 0, 1, 3. -/
def corrupted : List Nat := packed.set 3918 (packed.getD 3918 0 + 3 * 4294967296)

/-- **The corrupted weight is refused.** The tail 0, 1, 2, 3 had a load of 65,533, and now it has one more than allowed. -/
theorem wrong_weight : corrupted.length = packed.length ∧
    part usual 6 (trie (corrupted.map spread)) (masks frozen 524287 named) 0 [] [1, 2, 3, 4, 5, 6] = 0 := by decide +kernel

/-- **Without the last case the others leave a list out**: step REP142's list, which has all four tails. -/
theorem left_out : ∀ w ∈ [[4, 3, 2], [4, 2, 0, 1, 5], [2, 1, 6, 5, 4, 3], [3, 1, 6, 5, 4, 2]], w ∈ tails :=
  fun w hw => of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : List.all [[4, 3, 2], [4, 2, 0, 1, 5], [2, 1, 6, 5, 4, 3],
    [3, 1, 6, 5, 4, 2]] (fun w => decide (w ∈ tails)) = true) w hw)

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP188.shared_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.shared_least
/-- info: 'Cleap.Tests.REP188.root_fine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.root_fine
/-- info: 'Cleap.Tests.REP188.root_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.root_sum
/-- info: 'Cleap.Tests.REP188.part0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part0
/-- info: 'Cleap.Tests.REP188.part1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part1
/-- info: 'Cleap.Tests.REP188.part2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part2
/-- info: 'Cleap.Tests.REP188.part3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part3
/-- info: 'Cleap.Tests.REP188.part4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part4
/-- info: 'Cleap.Tests.REP188.part5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part5
/-- info: 'Cleap.Tests.REP188.part6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.part6
/-- info: 'Cleap.Tests.REP188.walked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.walked
/-- info: 'Cleap.Tests.REP188.room' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.room
/-- info: 'Cleap.Tests.REP188.apart' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.apart
/-- info: 'Cleap.Tests.REP188.case0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.case0
/-- info: 'Cleap.Tests.REP188.case1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.case1
/-- info: 'Cleap.Tests.REP188.case2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.case2
/-- info: 'Cleap.Tests.REP188.case3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.case3
/-- info: 'Cleap.Tests.REP188.case4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.case4
/-- info: 'Cleap.Tests.REP188.region_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.region_bound
/-- info: 'Cleap.Tests.REP188.region_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.region_reached
/-- info: 'Cleap.Tests.REP188.shorter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.shorter
/-- info: 'Cleap.Tests.REP188.wrong_weight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.wrong_weight
/-- info: 'Cleap.Tests.REP188.left_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP188.left_out

end Cleap.Tests.REP188
