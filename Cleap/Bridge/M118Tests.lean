import Cleap.Bridge.M30Tests
import Cleap.Bridge.M118Lost

/-!
# Cleap.Bridge.M118Tests: points lost and kept by dividing the guards (step M118)

doc/TASK-LEAN-AFTER-976.md M118 (PR 1017); doc/reports/REPORT-M118.md. The kernel runs the finder itself here. A row `⟨g, cs, k⟩` of guard `g` says `cs · y + k ≤ 0`.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M30Bound (seek seek_result Stop)
open Cleap.Bridge.M46Allow (Found Limits find)
open Cleap.Bridge.M56Scale (scaled seekScaled divides)
open Cleap.Bridge.M118Lost

namespace Cleap.Bridge.M118Tests

/-- What the finder says: whether it excludes, its point, and why it stopped. -/
def said {n : Nat} {gs : List Con} : Found n gs → Bool × Option (List Nat) × Option Stop
  | .replied r => (r.excludes, point? r, M30Tests.stop? r)
  | .short _ why => (false, none, some why)

/-- From the guards as they are, and from the divided ones. -/
def both (n : Nat) (gs : List Con) : (Bool × Option (List Nat) × Option Stop) × Bool × Option (List Nat) × Option Stop :=
  (said (find {} n gs).1, said (find {} n (scaled n gs)).1)

/-! ## The family -/

/-- **The brief's example is one of the family**: `2a + 2b ≥ 9` and `b ≥ 3a`. -/
theorem example_lost : guards 3 5 = [⟨1, [-2, -2], 9⟩, ⟨2, [3, -1], 0⟩] ∧ both 2 (guards 3 5) = ((false, some [0, 5], none), false, none, some .closed) := by decide +kernel

/-- **The same from the theorem**, for a constant and a slope of twelve digits. There are 10¹² divisors for the second guard, and the finder needs one of them. -/
theorem large_lost : foundPoint? (find { divisors := 1 } 2 (guards 1000000000000 999999999999)).1 = some [0, 999999999999] ∧
    ∀ lim : Limits, foundPoint? (find lim 2 (scaled 2 (guards 1000000000000 999999999999))).1 = none :=
  let h := lost (s := 1000000000000) (n := 999999999999) (by decide) (by decide) (by decide)
  ⟨h.2.1 _ (by decide) (by decide) (by decide) (by decide), h.2.2⟩

/-- **The theorem's condition is the exact one** for slopes and constants up to 5: a point is lost where `s + 1` doesn't divide `n`, and the divided guards in the other order always have
one. -/
theorem small_ones : ((List.range 5).all fun s => (List.range 5).all fun n =>
    let gs := guards (s + 1) (n + 1)
    (foundPoint? (find {} 2 gs).1).isSome && (foundPoint? (find {} 2 (scaled 2 gs)).1).isNone == ((n + 1) % (s + 2) != 0) &&
    (foundPoint? (find {} 2 (scaled 2 gs.reverse)).1).isSome) = true := by decide +kernel

/-- **The limits of the theorem can't be smaller.** With one round, five steps, two facts or no divisor there is no point. -/
theorem limits_needed : [({ rounds := 1 } : Limits), { pivots := 5 }, { facts := 2 }, { divisors := 0 }].map (fun lim => foundPoint? (find lim 2 (guards 3 5)).1) =
      [none, none, none, none] ∧
    foundPoint? (find { rounds := 2, pivots := 6, facts := 3, divisors := 1 } 2 (guards 3 5)).1 = some [0, 5] := by decide +kernel

/-! ## On a request -/

/-- The original term has a result, with the evidence from its point. The search on the divided guards is silent about it, and excludes nothing. -/
theorem request : (∃ v, Total v ∧ Derives .nil (query 2 [([-2, -2], 9), ([3, -1], 0)]) v) ∧
    (seekScaled {} .nil (query 2 [([-2, -2], 9), ([3, -1], 0)])).1.solves = false ∧ (seekScaled {} .nil (query 2 [([-2, -2], 9), ([3, -1], 0)])).1.excludes = false :=
  ⟨seek_result (lim := {}) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-! ## Controls: signs, primitive rows, exact constants -/

/-- **The sign of the first guard reversed**: `2a + 2b ≤ 9` and `b ≥ 3a`. The origin is a solution, and `origin_kept` applies. -/
theorem reversed_first : both 2 [⟨1, [2, 2], -9⟩, ⟨2, [3, -1], 0⟩] = ((false, some [0, 0], none), false, some [0, 0], none) := by decide +kernel

/-- **The sign of the second one reversed**: `b ≤ 3a`. Nothing is lost here, although the constant isn't a multiple and the origin is no solution. -/
theorem reversed_second : both 2 [⟨1, [-2, -2], 9⟩, ⟨2, [-3, 1], 0⟩] = ((false, some [5, 0], none), false, some [5, 0], none) := by decide +kernel

/-- **Both signs together** say `2a + 2b = 9`, and both searches exclude it. -/
theorem both_signs : both 2 [⟨1, [-2, -2], 9⟩, ⟨2, [2, 2], -9⟩, ⟨3, [3, -1], 0⟩] = ((true, none, none), true, none, none) := by decide +kernel

/-- **A primitive first guard**: `a + b ≥ 5` as the request has it. Here it's the request as it is that has no point, and there is nothing to divide. -/
theorem primitive_first : let gs : List Con := [⟨1, [-1, -1], 5⟩, ⟨2, [3, -1], 0⟩]
    gs.all (!divides 2 ·) = true ∧ scaled 2 gs = gs ∧ both 2 gs = ((false, none, some .closed), false, none, some .closed) := by decide +kernel

/-- **A constant that is a multiple**, `2a + 2b ≥ 10`: both searches stop, for the reason of the divided one. So in the family it's the rounded constant that gives the original more. -/
theorem exact_first : both 2 [⟨1, [-2, -2], 10⟩, ⟨2, [3, -1], 0⟩] = ((false, none, some .closed), false, none, some .closed) := by decide +kernel

/-- **Exact constants aren't enough.** `a ≥ 2b + 4c` and `12c ≥ 9b + 6`: 3 divides 6, and the point is lost. The first round is the same on both sides, and the cuts after it aren't. -/
theorem exact_lost : both 3 [⟨1, [-1, 2, 4], 0⟩, ⟨2, [0, 9, -12], 6⟩] = ((false, some [12, 2, 2], none), false, none, some .closed) := by decide +kernel

/-- **Dividing can also find a point**, with exact constants. -/
theorem gained_exact : both 3 [⟨1, [-6, 0, 4], 14⟩, ⟨2, [4, -3, -1], 9⟩] = ((false, none, some .closed), false, some [3, 7, 0], none) := by decide +kernel

/-- And with a rounded one. -/
theorem gained_rounded : both 3 [⟨1, [4, -8, -4], 9⟩, ⟨2, [4, 2, -4], -3⟩] = ((false, none, some .closed), false, some [0, 0, 3], none) := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M118Lost.lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.lost
/-- info: 'Cleap.Bridge.M118Lost.lost_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.lost_closed
/-- info: 'Cleap.Bridge.M118Lost.lost_scaled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.lost_scaled
/-- info: 'Cleap.Bridge.M118Lost.kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.kept
/-- info: 'Cleap.Bridge.M118Lost.order_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.order_kept
/-- info: 'Cleap.Bridge.M118Lost.origin_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.origin_kept
/-- info: 'Cleap.Bridge.M118Lost.primitive_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.primitive_kept
/-- info: 'Cleap.Bridge.M118Lost.same_solutions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M118Lost.same_solutions

end Cleap.Bridge.M118Tests
