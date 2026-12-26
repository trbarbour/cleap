import Cleap.Bridge.M21Client
import Cleap.Bridge.M69Score

/-!
# Cleap.Bridge.M69Tests: which unknown goes first (step M69)

doc/TASK-LEAN-AFTER-726.md M69; doc/reports/REPORT-M69.md. A guard is its coefficients, in the order of the unknowns, and its constant. The unknowns are `a, s, t`.
The first one, `a`, is the result and stays.
-/

open Cleap.Source (Total Derives Val Ty)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Reply Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M53Mixed
open Cleap.Bridge.M69Score

namespace Cleap.Bridge.M69Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- `a ≤ 19t ≤ a + 3`, and `a ≤ 2s`, `3a - 10 ≤ 2s`, `2s ≤ a`. -/
def far : Guards := [([1, 0, -19], 0), ([-1, 0, 19], -3), ([1, -2, 0], 0), ([3, -2, 0], -10), ([-1, 2, 0], 0)]

def after (order : List Nat) : Outcome 3 (rows 3 far) := run 200 3 order (rows 3 far)

def scoreAfter (order : List Nat) : Score := scoreOf (after order).size (remains (after order)).1 (remains (after order)).2

/-- The answers for the values from 0 to 7, each with the number of cases. -/
def answers (order : List Nat) (cap : Nat := 256) : List (Option Bool × Nat) :=
  (List.range 8).map fun m => let (a, w) := ask { cases := cap } (after order) m; (says a, w.cases)

def chosen (p : Policy) : List Nat := (planned p 200 3 [1, 2] (rows 3 far)).taken

/-! ## Few conditions, and a large modulus -/

/-- **Fewer conditions can be dearer.** Without `s` there are two conditions with the modulus 2, and without `t` one with 19. -/
theorem far_scores : scoreAfter [1] = ⟨2, 2, 5, 2⟩ ∧ scoreAfter [2] = ⟨1, 19, 4, 2⟩ := ⟨by decide +kernel, by decide +kernel⟩

/-- The brief's order takes the one condition, and so do the bits. The modulus takes the other. -/
theorem far_chosen : [Policy.written, .conditions, .bits, .retained, .modulus].map chosen = [[1], [2], [2], [2], [1]] := by decide +kernel

/-- **The same answers**, with 2 cases for each value that isn't one, or with 19. -/
theorem far_answers : answers [1] = (some true, 1) :: List.replicate 7 (some false, 2) ∧ answers [2] = (some true, 1) :: List.replicate 7 (some false, 19) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **With a limit of 10 cases one choice answers and the other doesn't.** No answer is a stop, and never a no. -/
theorem far_limited : answers [1] 10 = answers [1] ∧ answers [2] 10 = (some true, 1) :: List.replicate 7 (none, 10) := ⟨by decide +kernel, by decide +kernel⟩

/-- Without any elimination one case is enough here: the rows as they were, with the value put in. -/
theorem far_direct : answers [] = (some true, 1) :: List.replicate 7 (some false, 1) := by decide +kernel

theorem far_first (p : Policy) : KeepsFirst (planned p 200 3 [1, 2] (rows 3 far)) := planned_first (by decide) (by decide)

/-- **Whatever the policy, no answer contradicts another**, for each value and all limits. -/
theorem far_agree (p p' : Policy) (lim lim' : M45Lazy.Limits) (m : Nat) (b b' : Bool) (h : says (ask lim (planned p 200 3 [1, 2] (rows 3 far)) m).1 = some b)
    (h' : says (ask lim' (planned p' 200 3 [1, 2] (rows 3 far)) m).1 = some b') : b = b' := ask_agree (far_first p) (far_first p') h h'

/-! ## The conditions stay -/

/-- **A broken reading** forgets the conditions. The rows alone allow `a = 2` with `s = 1`, and 2 isn't a value: no multiple of 19 is from 2 to 5. -/
theorem careless_wrong : let qs := (remains (after [2])).2
    AllHold 19 (qs.filter fun q => !isCondition q) [2, 1] ∧ says (ask {} (after [2]) 2).1 = some false := ⟨by decide +kernel, by decide +kernel⟩

/-- `a ≤ 19t ≤ a + 3` and `a = 2s`. -/
def near : Guards := [([1, 0, -19], 0), ([-1, 0, 19], -3), ([1, -2, 0], 0), ([-1, 2, 0], 0)]

/-- **The hidden numbers come back at their own places**: for 18 they are `s = 9` and `t = 1`, in both orders, and they solve the original rows. For 17 the answer is no. -/
theorem near_witness : let back (order : List Nat) (m : Nat) : Option (List Nat) := match (ask {} (run 200 3 order (rows 3 near)) m).1 with
      | .point y .. => some ((run 200 3 order (rows 3 near)).lift (m :: y))
      | _ => none
    back [1] 18 = some [18, 9, 1] ∧ back [2] 18 = some [18, 9, 1] ∧ back [1] 17 = none ∧ back [2] 17 = none ∧ Holds (rows 3 near) [18, 9, 1] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Which unknowns are left is part of the outcome. -/
theorem near_kept : (run 200 3 [1] (rows 3 near)).kept = [0, 2] ∧ (run 200 3 [2] (rows 3 near)).kept = [0, 1] := ⟨by decide +kernel, by decide +kernel⟩

/-- **An order that takes the first unknown out** has another question left. Without `KeepsFirst` the answers would be about `s`: 9 passes here, and 9 isn't a value of `a`. -/
theorem first_needed : let o := run 200 3 [0] (rows 3 near)
    ¬ KeepsFirst o ∧ says (ask {} o 9).1 = some true ∧ says (ask {} (run 200 3 [1] (rows 3 near)) 9).1 = some false :=
  ⟨by show ¬ _ = _; decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The original term -/

/-- **18 is a value of the term, and 17 isn't.** -/
theorem near_values : Derives .nil (query 3 near) (.ofNat 18) ∧ ¬ Derives .nil (query 3 near) (.ofNat 17) := by
  have key := fun (m : Nat) (b : Bool) (h : says (ask {} (run 200 (system (numIx .nil) 0 (query 3 near)).1 [1] (rows 3 near)) m).1 = some b) =>
    derives_iff_says (e := query 3 near) (by decide +kernel) (run_first (by decide +kernel) (by decide)) (Total.ofNat m) (PairSound.num?_ofNat m) h
  exact ⟨(key 18 true (by decide +kernel)).mpr rfl, fun h => Bool.false_ne_true ((key 17 false (by decide +kernel)).mp h)⟩

/-! ## Choices and limits -/

/-- **Equal keys go by the written order**, and an empty list has no choice. -/
theorem ties : pick (fun x : Nat × Nat => [x.2]) [(1, 5), (2, 3), (3, 3)] = some (2, 3) ∧ pick (fun _ : Nat => []) [4, 5] = some 4 ∧
    pick (fun _ : Nat => []) [] = none := ⟨by rfl, by rfl, by rfl⟩

/-- Only the first difference counts. -/
theorem keys : before [1, 9] [2, 0] = true ∧ before [2, 0] [1, 9] = false ∧ before [1, 2] [1, 3] = true := ⟨by rfl, by rfl, by rfl⟩

/-- **Each candidate would leave more needs than the limit**: then nothing is taken out, and the rows stay as they were. -/
theorem too_wide : let o := planned .modulus 3 3 [1, 2] (rows 3 far)
    o.taken = [] ∧ (remains o).1 = 1 ∧ (remains o).2 = (rows 3 far).map .row := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A plan goes on while only rows are left: `s ≤ 2t`, `2t + 3s ≤ a` and `1 ≤ s`. The written choice and the bits stop at the condition, the others take both out. -/
theorem goes_on : let five : Guards := [([0, 1, -2], 0), ([-1, 3, 2], 0), ([0, -1, 0], 1)]
    [Policy.written, .conditions, .bits, .retained, .modulus].map (fun p => (planned p 200 3 [2, 1] (rows 3 five)).taken) = [[2], [1, 2], [2], [1, 2], [1, 2]] := by
  decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M69Score.conditions_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.conditions_zero
/--
info: 'Cleap.Bridge.M69Score.pick_least' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M69Score.pick_least
/--
info: 'Cleap.Bridge.M69Score.plan_hidden' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.plan_hidden
/--
info: 'Cleap.Bridge.M69Score.remains_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.remains_iff
/--
info: 'Cleap.Bridge.M69Score.asked_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.asked_iff
/--
info: 'Cleap.Bridge.M69Score.ask_agree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.ask_agree
/--
info: 'Cleap.Bridge.M69Score.ask_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.ask_witness
/--
info: 'Cleap.Bridge.M69Score.run_first' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.run_first
/--
info: 'Cleap.Bridge.M69Score.planned_first' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.planned_first
/--
info: 'Cleap.Bridge.M69Score.derives_iff_says' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M69Score.derives_iff_says
/--
info: 'Cleap.Bridge.M69Tests.far_agree' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms far_agree
/--
info: 'Cleap.Bridge.M69Tests.far_answers' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms far_answers
/--
info: 'Cleap.Bridge.M69Tests.near_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms near_values
/--
info: 'Cleap.Bridge.M69Tests.first_needed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms first_needed

end Cleap.Bridge.M69Tests
