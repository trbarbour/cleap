import Cleap.Bridge.M40Tests
import Cleap.Bridge.M62Choose

/-!
# Cleap.Bridge.M62Tests: which search for numbers goes first (step M62)

doc/TASK-LEAN-AFTER-692.md M62; doc/reports/REPORT-M62.md. The kernel runs the program and the check on the term here. `scripts/m62` has the measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M34Tests (rowsOf stalled drifting)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M40Tests (near shown)
open Cleap.Bridge.M62Choose

namespace Cleap.Bridge.M62Tests

/-- Up to 65,535, as in the measurement. -/
def sides : List Nat := (List.range 17).map (2 ^ · - 1)

/-- Near: 2,000 numbers in the boxes first. Far: `dive` alone. -/
def policy (f : Feature) (bound : Nat) : Policy := ⟨f, bound, .boxes 2000, .boxes 0⟩

def run (p : Policy) (n : Nat) (s : Guards) (b : Budget := {}) : Run := choose b sides p n (rowsOf n s)

/-- The bounds of the measurement. -/
def looks (n : Nat) (s : Guards) : List Bool := [Feature.constant.near 40 (rowsOf n s), Feature.ratio.near 8 (rowsOf n s), Feature.reach.near 8 (rowsOf n s)]

/-! ## Each order has its request -/

/-- `Bb:824` of the requests of `scripts/m62`. -/
def distant : Guards := [([5, 3, -4], 158), ([-5, 4, 1], 683), ([1, 3, -1], 95), ([3, -1, -1], 370)]

/-- **`near` needs the boxes first and `distant` needs `dive` first**: with 1,000 for everything, the other order finds nothing. The look tells them apart. -/
theorem each_order :
    run (policy .reach 8) 4 near { total := 1000 } = ⟨.numbers [4, 6, 0, 1], some .boxes, ⟨0, 0, 30⟩, {}⟩ ∧
    run (policy .reach 8) 3 distant { total := 1000 } = ⟨.numbers [2518, 1327, 6597], some .dive, {}, ⟨2, 15, 0⟩⟩ ∧
    (follow { total := 1000 } sides 1000 (.boxes 0) 4 (rowsOf 4 near)).proposal = .spent ∧
    follow { total := 1000 } sides 1000 (.boxes 2000) 3 (rowsOf 3 distant) = ⟨.spent, none, ⟨0, 0, 1000⟩, {}⟩ := by decide +kernel

theorem distant_result : ∃ v, Total v ∧ Derives .nil (query 3 distant) v := choose_sound (b := {}) (sides := sides) (p := policy .reach 8)
  (by decide +kernel)

/-! ## What the features see -/

/-- **The same largest constant, and other solutions**: `a ≥ 40`, and `40a ≥ 40`, which 1 solves. The constant can't tell them apart. The other two do. -/
theorem same_constant :
    looks 1 [([-1], 40)] = [true, false, false] ∧ looks 1 [([-40], 40)] = [true, true, true] ∧
    (run (policy .reach 8) 1 [([-1], 40)]).proposal = .numbers [40] ∧ (run (policy .reach 8) 1 [([-40], 40)]).proposal = .numbers [1] := by decide +kernel

/-- **"Far" is a proof with `reach` only.** `a + b + c ≥ 20` has a solution with all numbers up to 7, and `ratio` says "far" at 8. By `reach_far` the
feature `reach` can't. -/
theorem ratio_is_a_guess :
    looks 3 [([-1, -1, -1], 20)] = [true, false, true] ∧ (run (policy .reach 8) 3 [([-1, -1, -1], 20)]).proposal = .numbers [6, 7, 7] := by decide +kernel

/-- `a ≥ 8` and `b ≥ 8a`. -/
def chained : Guards := [([-1, 0], 8), ([8, -1], 0)]

/-- **"Near" is no proof with any of them**: all solutions of `chained` have `b ≥ 64`. -/
theorem near_is_a_guess :
    looks 2 chained = [true, true, true] ∧ ∀ y : List Nat, Sol (rowsOf 2 chained) y → 64 ≤ y.getD 1 0 := by
  refine ⟨by decide +kernel, fun y h => ?_⟩
  have h1 : dot [-1, 0] y + 8 ≤ 0 := of_decide_eq_true (h ⟨1, [-1, 0], 8⟩ (by decide +kernel))
  have h2 : dot [8, -1] y + 0 ≤ 0 := of_decide_eq_true (h ⟨2, [8, -1], 0⟩ (by decide +kernel))
  match y with
  | [] => exact absurd h1 (by decide)
  | [a] =>
    change -1 * (a : Int) + 0 + 8 ≤ 0 at h1
    change 8 * (a : Int) + 0 + 0 ≤ 0 at h2
    omega
  | a :: b :: y =>
    change -1 * (a : Int) + (0 * (b : Int) + _) + 8 ≤ 0 at h1
    change 8 * (a : Int) + (-1 * (b : Int) + _) + 0 ≤ 0 at h2
    show 64 ≤ b
    have z : dot [] y = 0 := by cases y <;> rfl
    rw [z] at h1 h2
    omega

/-- The bound is a cutoff: a constant of 40 is near at 40 and far at 39. -/
theorem cutoff :
    (policy .constant 40).plan (rowsOf 1 [([-1], 40)]) = .boxes 2000 ∧ (policy .constant 39).plan (rowsOf 1 [([-1], 40)]) = .boxes 0 := by decide +kernel

/-! ## A common factor -/

/-- `Q:2895` of the requests of `scripts/m62`. -/
def two : Guards := [([-5, -3, 2], 7), ([4, -5, 2], 2), ([-5, -5, -2], -5), ([0, -2, 5], 8), ([0, 2, -5], -8)]

def doubled : Guards := two.map fun (cs, k) => (cs.map (2 * ·), 2 * k)

/-- **With the constant as the feature, a common factor changes the result.** The two systems have the same solutions. One gets 0 and the other 4. -/
theorem factor_changes :
    shown (proposer {} sides (policy .constant 8)) 3 two = .result (some 0) [0, 4, 0] ∧
    shown (proposer {} sides (policy .constant 8)) 3 doubled = .result (some 4) [4, 4, 0] := by decide +kernel

/-- With the other two it changes nothing. For all requests that is `plan_scaled`. -/
theorem factor_ignored :
    [Feature.ratio, .reach].map (fun f => shown (proposer {} sides (policy f 8)) 3 doubled) =
      [.result (some 0) [0, 4, 0], .result (some 0) [0, 4, 0]] := by decide +kernel

/-! ## What a client may rely on -/

/-- **Any result will do**: whatever the policy, what is found is a result. **The first result will not**: the policies above give the value 0 or 4. A client
that asks whether 4 is a result gets the same reply from both. -/
theorem contracts :
    (∀ (b : Budget) (p : Policy), (recoverAny (proposer b sides p) .nil (query 3 two)).isFound = true → ∃ v, Total v ∧ Derives .nil (query 3 two) v) ∧
    (recoverValue (proposer {} sides (policy .constant 8)) .nil (query 3 two) (.ofNat 4)).isFound = true ∧
    (recoverValue (proposer {} sides (policy .constant 0)) .nil (query 3 two) (.ofNat 4)).isFound = true :=
  ⟨fun _ _ h => choose_sound h, by decide +kernel, by decide +kernel⟩

/-! ## The budget and requests without a result -/

/-- **The look is paid for**: `near` needs 30 numbers, and 32 is enough while 31 isn't. -/
theorem look_paid :
    (run (policy .reach 8) 4 near { total := 32 }).proposal = .numbers [4, 6, 0, 1] ∧
    run (policy .reach 8) 4 near { total := 31 } = ⟨.spent, none, ⟨0, 0, 29⟩, {}⟩ := by decide +kernel

/-- **A request without a result stays open** with every feature. Step M34 has the evidence that there is none. -/
theorem inconsistent :
    [Feature.constant, .ratio, .reach].map (fun f => shown (proposer {} sides (policy f 8)) 2 stalled) = [.open false, .open false, .open false] ∧
    ∀ (b : Budget) (sides : List Nat) (p : Policy), (recoverAny (proposer b sides p) .nil (query 2 stalled)).isFound = false :=
  ⟨by decide +kernel, fun _ _ _ => choose_excl M34Tests.stalled_excl⟩

/-- `drifting` has no result either, and looks near. Its numbers use up the budget. -/
theorem exhausted : run (policy .reach 8) 3 drifting { total := 1500 } = ⟨.spent, none, ⟨0, 0, 1498⟩, {}⟩ := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M62Choose.near_scaled' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.near_scaled
/--
info: 'Cleap.Bridge.M62Choose.holds_times' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M62Choose.holds_times
/--
info: 'Cleap.Bridge.M62Choose.reach_far' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.reach_far
/--
info: 'Cleap.Bridge.M62Choose.follow_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.follow_cost
/--
info: 'Cleap.Bridge.M62Choose.choose_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.choose_cost
/--
info: 'Cleap.Bridge.M62Choose.follow_origin' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M62Choose.follow_origin
/--
info: 'Cleap.Bridge.M62Choose.plan_scaled' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.plan_scaled
/--
info: 'Cleap.Bridge.M62Choose.choose_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.choose_sound
/--
info: 'Cleap.Bridge.M62Choose.choose_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.choose_value
/--
info: 'Cleap.Bridge.M62Choose.choose_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M62Choose.choose_excl

end Cleap.Bridge.M62Tests
