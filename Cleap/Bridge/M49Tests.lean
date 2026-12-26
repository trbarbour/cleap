import Cleap.Bridge.M40Tests
import Cleap.Bridge.M49Turns

/-!
# Cleap.Bridge.M49Tests: small boxes for a while, then splits, with one budget (step M49)

doc/TASK-LEAN-AFTER-654.md M49; doc/reports/REPORT-M49.md. The kernel runs the program and the check on the term here. `scripts/m49` has the measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M34Tests (rowsOf stalled drifting)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M40Tests (sides solvable near far shown)
open Cleap.Bridge.M49Turns

namespace Cleap.Bridge.M49Tests

def run (b : Budget) (pre n : Nat) (s : Guards) : Run := turns b sides pre n (rowsOf n s)

/-! ## The two cases, and the cutoff between them -/

/-- `A:4745` needs 12 numbers, or 14 simplex steps. **With a prefix of 12 `dive` isn't started, and with 11 it is**, after 11 numbers in vain. -/
theorem cutoff :
    run {} 12 3 solvable = ⟨.numbers [6, 3, 0], some .boxes, ⟨0, 0, 12⟩, {}⟩ ∧
    run {} 11 3 solvable = ⟨.numbers [6, 3, 0], some .dive, ⟨0, 0, 11⟩, ⟨2, 14, 0⟩⟩ ∧
    run {} 0 3 solvable = ⟨.numbers [6, 3, 0], some .dive, {}, ⟨2, 14, 0⟩⟩ := by decide +kernel

theorem solvable_result : ∃ v, Total v ∧ Derives .nil (query 3 solvable) v := turns_sound (b := {}) (sides := sides) (pre := 11) (by decide +kernel)

/-- **Both cohorts have their example.** `near` takes the boxes 30 numbers and `dive` 1,002 steps. `far` has no small solution, and the prefix is in vain. -/
theorem near_and_far :
    run {} 30 4 near = ⟨.numbers [4, 6, 0, 1], some .boxes, ⟨0, 0, 30⟩, {}⟩ ∧
    run {} 29 4 near = ⟨.numbers [4, 6, 0, 1], some .dive, ⟨0, 0, 29⟩, ⟨20, 1002, 0⟩⟩ ∧
    (run {} 20 3 far).proposal = .numbers [1693, 1127, 0] ∧ (run {} 20 3 far).origin = some .dive := by decide +kernel

/-! ## The witness changes -/

/-- `I:1985` of step M34's requests. -/
def twofold : Guards := [([-3, -5], 0), ([3, -2], 3), ([-5, 1], 8), ([3, -5], 3)]

/-- **A prefix can change the numbers that a client sees**: 3 and 6 from the boxes, 3 and 7 from `dive`. Both are results of the term. -/
theorem changed :
    shown (proposer {} sides 0) 2 twofold = .result (some 3) [3, 7] ∧ shown (proposer {} sides 20) 2 twofold = .result (some 3) [3, 6] ∧
    (run {} 0 2 twofold).origin = some .dive ∧ (run {} 20 2 twofold).origin = some .boxes := by decide +kernel

/-! ## One budget -/

/-- **A prefix in vain can cost the result.** 210 is just enough for 14 steps. After 5 numbers in vain only 13 are left, and the reply is that the
budget is used up. With 215 there is enough for both. With 209 there is no result without a prefix either. -/
theorem shared :
    (run { total := 210 } 0 3 solvable).proposal = .numbers [6, 3, 0] ∧ run { total := 210 } 5 3 solvable = ⟨.spent, none, ⟨0, 0, 5⟩, ⟨2, 13, 0⟩⟩ ∧
    (run { total := 215 } 5 3 solvable).proposal = .numbers [6, 3, 0] ∧ (run { total := 209 } 0 3 solvable).proposal = .spent := by decide +kernel

/-- A prefix that is longer than the budget gets the budget, and nothing is left for `dive`. -/
theorem all_for_the_prefix :
    run { total := 11 } 2000 3 solvable = ⟨.spent, none, ⟨0, 0, 11⟩, ⟨0, 0, 0⟩⟩ ∧ (run { total := 12 } 2000 3 solvable).origin = some .boxes := by decide +kernel

/-! ## Requests without a result -/

/-- **The prefix and the splits come to an end, and "open" is all that is said.** Step M34 has the evidence that there is no result. -/
theorem inconsistent :
    (List.map (fun pre => shown (proposer {} sides pre) 2 stalled) [0, 20, 200]) = [.open false, .open false, .open false] ∧
    ∀ (b : Budget) (sides : List Nat) (pre : Nat), (recoverAny (proposer b sides pre) .nil (query 2 stalled)).isFound = false :=
  ⟨by decide +kernel, fun _ _ _ => turns_excl M34Tests.stalled_excl⟩

/-- **An exhaustion says something else than an end**: `drifting` has no result either, and the budget is used up before the splits end. -/
theorem exhausted :
    run { total := 1500 } 20 3 drifting = ⟨.spent, none, ⟨0, 0, 20⟩, ⟨8, 98, 0⟩⟩ ∧
    shown (proposer { total := 1500 } sides 20) 3 drifting = .open true := by decide +kernel

/-! ## Numbers from outside -/

/-- **Supplied numbers have another way in.** The term accepts them, or refuses them with a reason, and no `Run` can say that it found them: its numbers have
an origin, and that is one of its two searches. -/
theorem supplied :
    shown (given [6, 4, 0]) 3 solvable = .result (some 6) [6, 4, 0] ∧ shown (given [3, 6, 0]) 3 solvable = .refused [3, 6, 0] (.guard 1) ∧
    ∀ (b : Budget) (sides : List Nat) (pre n : Nat) (gs : List Con) (y : List Nat), (turns b sides pre n gs).proposal = .numbers y →
      (turns b sides pre n gs).origin = some .boxes ∨ (turns b sides pre n gs).origin = some .dive := by
  refine ⟨by decide +kernel, by decide +kernel, fun b sides pre n gs y h => ?_⟩
  have ho := turns_origin b sides pre n gs
  rw [h] at ho
  generalize (turns b sides pre n gs).origin = o at ho ⊢
  match o, ho with
  | some .boxes, _ => exact .inl rfl
  | some .dive, _ => exact .inr rfl

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M49Turns.turns_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M49Turns.turns_cost
/--
info: 'Cleap.Bridge.M49Turns.descend_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M49Turns.descend_le
/--
info: 'Cleap.Bridge.M49Turns.turns_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M49Turns.turns_zero
/--
info: 'Cleap.Bridge.M49Turns.turns_first' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M49Turns.turns_first
/--
info: 'Cleap.Bridge.M49Turns.turns_then' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M49Turns.turns_then
/--
info: 'Cleap.Bridge.M49Turns.turns_origin' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M49Turns.turns_origin
/--
info: 'Cleap.Bridge.M49Turns.turns_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M49Turns.turns_sound
/--
info: 'Cleap.Bridge.M49Turns.turns_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M49Turns.turns_value
/--
info: 'Cleap.Bridge.M49Turns.turns_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M49Turns.turns_excl

end Cleap.Bridge.M49Tests
