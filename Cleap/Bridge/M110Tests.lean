import Cleap.Bridge.M110Over

/-!
# Cleap.Bridge.M110Tests: the first number over a limit (step M110)

doc/TASK-LEAN-AFTER-928.md M110; doc/reports/REPORT-M110.md. The kernel runs the steps here. `scripts/m110` has the measurement.
-/

namespace Cleap.Bridge.M110Tests

open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits
open Cleap.Bridge.M87Exact (Good)
open Cleap.Bridge.M110Over

/-- The digits of a step: before the division, after it, in the new table, and step M57's bound for it. -/
def digits (t : Tab) (p : Eqn) (q : Nat) : Nat × Nat × Nat := (longest (Op.pivot t p q).touched, Tab.size (t.pivot p q), (Op.pivot t p q).need)

/-- The numbers of the equation of row `i` after the step, constant first. -/
def left (t : Tab) (p : Eqn) (q i : Nat) : List Int := ((t.pivot p q).eqns.filter (·.owner = .row i)).flatMap numbers

/-- The equations of the corner that `Tab.settle` reaches with this many steps. Nothing, where it reaches none. -/
def corner (fuel : Nat) (t : Tab) : List (List Int) := match (t.settle fuel).1 with
  | .reached u => u.eqns.map numbers
  | .clash .. | .spent => []

/-! ## Three tables with 7, so with three digits -/

/-- **The finder's first step**, from `7b + 7 ≤ 7a` and `7a + 7b ≤ 7`: seven digits, and all of them stay. -/
theorem first_step_seven :
    let t := start 2 [(.row 0, ([-7, 7], 7)), (.row 1, ([7, 7], -7))]
    Tab.size t = 3 ∧ digits t ⟨.row 0, [-7, 7], -7⟩ 0 = (7, 7, 7) ∧
    corner 1 t = [[7, -1, -7], [0, 7, 98]] := by decide +kernel

/-- **With the denominator 2** six digits stay of the seven, and with 7 four. These are the second steps of `Tab.settle` from three guards. -/
theorem second_step_seven :
    Tab.size (start 2 (guards 2 7 7)) = 3 ∧ digits (middle 2 7) ⟨.row 1, [7, -7], -7⟩ 1 = (7, 6, 7) ∧ (Tab.all (after 2 7 7)).contains 49 = true ∧
    Tab.size (start 2 (guards 7 7 2)) = 3 ∧ digits (middle 7 7) ⟨.row 1, [7, -7], -7⟩ 1 = (7, 4, 7) ∧ (Tab.all (after 7 7 2)).contains 14 = true := by decide +kernel

/-- As an instance of the theorem: 64 digits, and the denominator 2. The next step makes a number of 129 digits. -/
theorem sixty_four : Good (middle 2 (2 ^ 64 - 1 : Nat)) ∧ Tab.size (middle 2 (2 ^ 64 - 1 : Nat)) = 64 ∧
    ∃ z ∈ (Op.pivot (middle 2 (2 ^ 64 - 1 : Nat)) ⟨.row 1, [(2 ^ 64 - 1 : Nat), -(2 ^ 64 - 1 : Nat)], -(2 ^ 64 - 1 : Nat)⟩ 1).touched, len z = 129 :=
  have h := sharp (d := 64) (D := 2) (e := 2 ^ 64 - 1) (by decide) (by decide) (by decide) rfl
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The guards have a solution**, and step M30's finder finds it after these two steps. -/
theorem found : (match (M30Bound.find {} 2 [⟨1, [-2, -1], 1⟩, ⟨2, [7, 0], 0⟩, ⟨3, [7, 7], -7⟩]).1 with | .point y .. => some y | _ => none) = some [0, 1] := by decide +kernel

/-! ## Where the digits aren't needed -/

/-- One equation `r` beside the pivot `7 a + 7 b = 7`, with the denominator `den`. -/
def beside (den : Int) (entries : List Int) (const : Int) : Tab := ⟨den, [.unknown 0, .unknown 1], [⟨.row 0, [7, 7], 7⟩, ⟨.row 1, entries, const⟩]⟩

/-- **A copied row and one with the signs reversed.** All products have six digits and cancel, so nothing longer than the table stays. Step M57's bound can't see that, and asks for
seven. -/
theorem cancelled :
    digits (beside 1 [7, 7] 7) ⟨.row 0, [7, 7], 7⟩ 0 = (6, 3, 7) ∧ digits (beside 1 [-7, -7] (-7)) ⟨.row 0, [7, 7], 7⟩ 0 = (6, 3, 7) ∧
    left (beside 1 [7, 7] 7) ⟨.row 0, [7, 7], 7⟩ 0 1 = [0, -7, 0] := by decide +kernel

/-- **One sign reversed** makes the two products add up, in that place alone. -/
theorem doubled :
    digits (beside 1 [-7, 7] (-7)) ⟨.row 0, [7, 7], 7⟩ 0 = (7, 7, 7) ∧ left (beside 1 [-7, 7] (-7)) ⟨.row 0, [7, 7], 7⟩ 0 1 = [0, 7, 98] := by decide +kernel

/-- One digit: the longest difference is 2, with two digits, though step M57's bound asks for three. -/
theorem one : digits ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [1, 1], 1⟩, ⟨.row 1, [-1, 1], 1⟩]⟩ ⟨.row 0, [1, 1], 1⟩ 0 = (2, 2, 3) := by decide +kernel

/-! ## A table that isn't good -/

/-- **Well-shaped, but not good.** With the denominator 3 the division isn't exact, and -33 stays, with six digits. In a good table that number is a multiple of 3 before the division.
Of those that three digits can make 84 is the largest, and 28 stays, with five. -/
theorem not_good :
    digits (beside 3 [7, -7] 0) ⟨.row 0, [7, 7], 7⟩ 0 = (7, 6, 7) ∧ left (beside 3 [7, -7] 0) ⟨.row 0, [7, 7], 7⟩ 0 1 = [-17, -7, -33] ∧
    ¬ Good (beside 3 [7, -7] 0) := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact absurd (h.exact (p := ⟨.row 0, [7, 7], 7⟩) (r := ⟨.row 1, [7, -7], 0⟩) (.head _) (.tail _ (.head _)) 0 (-7, 7) (.tail _ (.tail _ (.head _)))) (by decide)

/-- No good table with three digits and the denominator 3 does more in one place. -/
theorem at_most_84 : (List.range 99).all (fun n => n % 3 != 0 || n ≤ 84 || (List.range 8).all fun x => (List.range 8).all fun a =>
    (List.range 8).all fun b => (List.range 8).all fun y => x * a + b * y != n) = true := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M110Over.cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.cost
/--
info: 'Cleap.Bridge.M110Over.cost_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.cost_two
/--
info: 'Cleap.Bridge.M110Over.ratio_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.ratio_cost
/--
info: 'Cleap.Bridge.M110Over.settle_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.settle_two
/--
info: 'Cleap.Bridge.M110Over.needs_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.needs_all
/--
info: 'Cleap.Bridge.M110Over.first_needs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.first_needs
/--
info: 'Cleap.Bridge.M110Over.one_digit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.one_digit
/--
info: 'Cleap.Bridge.M110Over.sharp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M110Over.sharp
/--
info: 'Cleap.Bridge.M110Tests.sixty_four' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sixty_four
/--
info: 'Cleap.Bridge.M110Tests.not_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms not_good

end Cleap.Bridge.M110Tests
