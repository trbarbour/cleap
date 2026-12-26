import Cleap.Bridge.M54Combine

/-!
# Cleap.Bridge.M54Tests: rows that follow from several others (step M54)

doc/TASK-LEAN-AFTER-654.md M54; doc/reports/REPORT-M54.md. A row `(cs, k)` says `cs · x + k ≤ 0`. The unknowns are called x, y, z in their order.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M42Thin (pointwise dot_atMost)
open Cleap.Bridge.M54Combine

namespace Cleap.Bridge.M54Tests

/-! ## One deletion -/

/-- `x ≤ y`, `y ≤ z`, and `x ≤ z`, which follows. -/
def chain : List Row := [([1, -1, 0], 0), ([0, 1, -1], 0), ([1, 0, -1], 0)]

/-- **Transitivity**: the third row is the sum of the others. No other row alone shows it, so `pointwise` keeps it. -/
theorem transitivity : why? false chain ⟨2, 1, [1, 1]⟩ = none ∧ thin false [⟨2, 1, [1, 1]⟩] chain = [([1, -1, 0], 0), ([0, 1, -1], 0)] ∧ pointwise.clean chain = chain := by decide

/-- **The natural lower bound**: `x ≤ y + z` follows from `x ≤ y`, because of `0 ≤ z`. The coefficient of z is smaller in the row than in the sum, and that is allowed. -/
theorem lower_bound : why? false [([1, -1, 0], 0), ([1, -1, -1], 0)] ⟨1, 1, [1]⟩ = none := by decide

/-- **The multiplier 0 for the row** is refused, also where the others add up to nothing at all or to a contradiction. -/
theorem zero_multiplier : why? false chain ⟨2, 0, [0, 0]⟩ = some .zero ∧ why? true chain ⟨2, 0, [1, 1]⟩ = some .zero ∧
    why? true [([1], 0), ([0], 1), ([5], 7)] ⟨2, 0, [0, 1]⟩ = some .zero := by decide

/-- **The other direction doesn't follow**: `z ≤ x` from `x ≤ y` and `y ≤ z`. A multiplier below 0 would turn a row round, and can't be written down. -/
theorem reversed_sign : why? true [([1, -1, 0], 0), ([0, 1, -1], 0), ([-1, 0, 1], 0)] ⟨2, 1, [1, 1]⟩ = some (.coefficient 2 1 (-1)) ∧
    ¬ ∀ y, Holds [([1, -1, 0], 0), ([0, 1, -1], 0)] y → value ([-1, 0, 1], 0) y ≤ 0 :=
  ⟨by decide, fun h => absurd (h [0, 0, 1] (by unfold Holds; decide)) (by decide)⟩

/-- The other reasons: no such row, too few or too many multipliers, and a constant that is too large (`x ≤ z - 1` doesn't follow). -/
theorem refusals : why? true chain ⟨3, 1, [1, 1]⟩ = some (.noRow 3) ∧ why? true chain ⟨2, 1, [1]⟩ = some (.multipliers 2 1) ∧
    why? true chain ⟨2, 1, [1, 1, 0]⟩ = some (.multipliers 2 3) ∧
    why? true [([1, -1, 0], 0), ([0, 1, -1], 0), ([1, 0, -1], 1)] ⟨2, 1, [1, 1]⟩ = some (.constant 1 0) := by decide

/-! ## Rows that cite each other -/

/-- `x ≤ 3`, twice. -/
def twice : List Row := [([1], -3), ([1], -3)]

/-- **Each of the two follows from the other, and only one may go.** Each certificate is right for the original rows. One after the other, the second is refused, since the
row that it names isn't there any more. Without both rows 4 would be a solution. -/
theorem each_other : why? false twice ⟨0, 1, [1]⟩ = none ∧ why? false twice ⟨1, 1, [1]⟩ = none ∧
    thin false [⟨0, 1, [1]⟩, ⟨0, 1, [1]⟩] twice = [([1], -3)] ∧ refused? false 0 [⟨0, 1, [1]⟩, ⟨0, 1, [1]⟩] twice = some (1, .multipliers 0 1) ∧
    refused? false 0 [⟨0, 1, [1]⟩, ⟨0, 1, []⟩] twice = some (1, .coefficient 0 1 0) ∧ refused? false 0 [⟨0, 1, [1]⟩, ⟨1, 1, [1]⟩] twice = some (1, .noRow 1) ∧
    Holds [] [4] ∧ ¬ Holds twice [4] := ⟨by decide, by decide, by decide, by decide, by decide, by decide, nofun, fun h => absurd (h _ (.head _)) (by decide)⟩

/-- `x = y = z`, with all six inequalities. -/
def equal : List Row := [([1, -1, 0], 0), ([0, 1, -1], 0), ([-1, 0, 1], 0), ([-1, 1, 0], 0), ([0, -1, 1], 0), ([1, 0, -1], 0)]

/-- **A longer circle**: each of the six follows from two others. Three can go, and `x ≤ y ≤ z ≤ x` stays. -/
theorem circle : refused? false 0 [⟨5, 1, [1, 1, 0, 0, 0]⟩, ⟨4, 1, [1, 0, 1, 0]⟩, ⟨3, 1, [0, 1, 1]⟩] equal = none ∧
    thin false [⟨5, 1, [1, 1, 0, 0, 0]⟩, ⟨4, 1, [1, 0, 1, 0]⟩, ⟨3, 1, [0, 1, 1]⟩] equal = equal.take 3 := by decide

/-! ## Fractions and rounding -/

/-- `2x ≤ 4`, `3y ≤ 6` and `x + y ≤ 4`. -/
def halves : List Row := [([2, 0], -4), ([0, 3], -6), ([1, 1], -4)]

/-- **Denominators cleared**: `x + y ≤ 4` is a half of `2x ≤ 4` and a third of `3y ≤ 6`. So six times the row is three times the one and twice the other. -/
theorem denominators : clear 2 [⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩] = ⟨2, 6, [3, 2]⟩ ∧ why? false halves ⟨2, 6, [3, 2]⟩ = none := by decide

/-- **What needs rounding**: `x ≤ 0` follows from `2x ≤ 1` for whole numbers, and 1/2 satisfies the second alone. No exact certificate shows it. -/
theorem rounding : why? true [([2], -1), ([1], 0)] ⟨1, 2, [1]⟩ = none ∧ why? false [([2], -1), ([1], 0)] ⟨1, 2, [1]⟩ = some (.constant 0 (-1)) := by decide

/-- That is so for every certificate, and not only for this one. -/
theorem rounding_needed (d : Drop) (h : d.place = 1) : why? false [([2], -1), ([1], 0)] d ≠ none := by
  obtain ⟨_, m, ls⟩ := d
  cases h
  intro h
  obtain ⟨r, hr, hm, hl, ha, hk⟩ := why?_none.mp h
  cases hr
  match ls, hl with
  | [l], _ =>
    have h1 := dot_atMost ha [1]
    have h1 : (m : Int) * 1 * 1 + 0 ≤ ((l : Int) * 2) * 1 + 0 := h1
    have h2 : (m : Int) * 0 ≤ (l : Int) * -1 + 0 := of_decide_eq_true hk
    have hm : 0 < m := hm
    omega

/-- `2x ≤ 2y + 1`, `2y ≤ 2z + 1`, and `x ≤ z`. -/
def twoRoundings : List Row := [([2, -2, 0], -1), ([0, 2, -2], -1), ([1, 0, -1], 0)]

/-- **The first boundary**: `x ≤ z` follows, by `x ≤ y` and `y ≤ z`, but each of these needs a rounding of its own. One rounding at the end isn't enough, whatever the
multipliers are. -/
theorem two_roundings (d : Drop) (h : d.place = 2) : why? true twoRoundings d ≠ none ∧ ∀ x y z : Nat, Holds (twoRoundings.eraseIdx 2) [x, y, z] → x ≤ z := by
  constructor
  · obtain ⟨_, m, ls⟩ := d
    cases h
    intro h
    obtain ⟨r, hr, hm, hl, ha, hk⟩ := why?_none.mp h
    cases hr
    match ls, hl with
    | [k, l], _ =>
      have h1 : (m : Int) * 1 * 1 + ((m : Int) * 0 * 0 + ((m : Int) * -1 * 0 + 0)) ≤
          ((k : Int) * 2 + (l : Int) * 0) * 1 + (((k : Int) * -2 + (l : Int) * 2) * 0 + (((k : Int) * 0 + (l : Int) * -2) * 0 + 0)) := dot_atMost ha [1, 0, 0]
      have h2 : (m : Int) * 1 * 0 + ((m : Int) * 0 * 1 + ((m : Int) * -1 * 0 + 0)) ≤
          ((k : Int) * 2 + (l : Int) * 0) * 0 + (((k : Int) * -2 + (l : Int) * 2) * 1 + (((k : Int) * 0 + (l : Int) * -2) * 0 + 0)) := dot_atMost ha [0, 1, 0]
      have h3 : (m : Int) * 0 < (k : Int) * -1 + ((l : Int) * -1 + 0) + m := of_decide_eq_true hk
      have h4 : (m : Int) * 1 * 0 + ((m : Int) * 0 * 0 + ((m : Int) * -1 * 1 + 0)) ≤
          ((k : Int) * 2 + (l : Int) * 0) * 0 + (((k : Int) * -2 + (l : Int) * 2) * 0 + (((k : Int) * 0 + (l : Int) * -2) * 1 + 0)) := dot_atMost ha [0, 0, 1]
      omega
  · intro x y z h
    have h1 : 2 * (x : Int) + (-2 * (y : Int) + (0 * (z : Int) + 0)) + -1 ≤ 0 := h _ (.head _)
    have h2 : 0 * (x : Int) + (2 * (y : Int) + (-2 * (z : Int) + 0)) + -1 ≤ 0 := h _ (.tail _ (.head _))
    omega

/-- **With the multiplier 0** there is only the claim that nothing satisfies the rows: `x ≤ 1` and `2 ≤ x`. That isn't a deletion, and has its own check. -/
theorem contradiction : contradicts [1, 1] [([1], -1), ([-1], 2)] = true ∧ contradicts [1, 0] [([1], -1), ([-1], 2)] = false ∧
    ∀ y, ¬ Holds [([1], -1), ([-1], 2)] y := ⟨by decide, by decide, contradicts_sound (ls := [1, 1]) (by decide)⟩

/-! ## Several eliminations -/

/-- What a run shows: the last rows, and the numbers of rows as made and as left. Or why it stopped. -/
def shown (rounding : Bool) (n : Nat) (order : List Nat) (first : List Drop) (plans : List (List Drop)) (rows : List Row) : Except M35Chain.Stop (List Row × List (Nat × Nat)) :=
  (run rounding 200 n order first plans rows).map fun r => (r.out, r.counts)

/-- Request `A:3044` of step M25. -/
def difficult : List Row := [([2, -1, -1, 2], 4), ([0, -3, -2, 0], -2), ([-1, -3, 0, 0], -1), ([2, 1, 2, -3], 0), ([-1, 0, -2, -1], -4)]

/-- **An order that only a combination lets through.** After the first elimination, three times the other row covers `2b + 2c ≤ 3d`, whose 2 stops the driver. -/
theorem difficult_ends :
    (M42Thin.run pointwise 200 4 [1, 2, 3] difficult).map (·.out) = .error (.unsupported 2 1 ⟨0, 2⟩) ∧
    shown false 4 [1, 2, 3] [⟨1, 1, [0, 0, 0, 0]⟩, ⟨1, 1, [0, 0, 0]⟩, ⟨2, 1, [0, 0]⟩] [[⟨0, 1, [3]⟩]] difficult = .ok ([], [(5, 2), (2, 1), (1, 1), (0, 0)]) :=
  ⟨by rfl, by rfl⟩

/-- **The hidden numbers are put back from the original rows**: for the visible value 0 this is a solution of all five. -/
theorem difficult_point : (run false 200 4 [1, 2, 3] [⟨1, 1, [0, 0, 0, 0]⟩, ⟨1, 1, [0, 0, 0]⟩, ⟨2, 1, [0, 0]⟩] [[⟨0, 1, [3]⟩]] difficult).toOption.map (·.chain.lift [0]) =
    some [0, 12, 0, 4] ∧ Holds difficult [0, 12, 0, 4] := ⟨by rfl, by unfold Holds; decide⟩

/-- **A wrong certificate costs only the gain.** The row stays, and the run is `pointwise`'s. -/
theorem wrong_certificate : shown false 4 [1, 2, 3] [⟨1, 1, [0, 0, 0, 0]⟩, ⟨1, 1, [0, 0, 0]⟩, ⟨2, 1, [0, 0]⟩] [[⟨0, 1, [1]⟩]] difficult = .error (.unsupported 2 1 ⟨0, 2⟩) := by rfl

/-- Request `N:433` of step M35. -/
def lost : List Row := [([0, 1, 0, 0, 1, 0], 2), ([0, 0, 0, 1, 1, 1], 1), ([0, 0, 0, 1, 1, 0], -1), ([-1, 0, 0, 0, 1, -1], 3), ([1, -1, 0, 0, 0, -1], -2), ([0, 1, 1, 0, -1, 0], -1),
  ([0, 0, 0, 1, 1, 0], 3)]

/-- **More deletions can lose an order that `pointwise` ends.** The first row goes, and what it would have become could have covered the row whose 2 stops the driver at the end. -/
theorem lost_stops : (M42Thin.run pointwise 200 6 [1, 2, 4, 5, 3] lost).toOption.isSome = true ∧
    shown false 6 [1, 2, 4, 5, 3] [⟨2, 1, [0, 0, 0, 0, 0, 1]⟩, ⟨2, 1, [0, 0, 0, 0, 1]⟩, ⟨0, 1, [0, 0, 1, 2]⟩] [[], [⟨2, 1, [0, 0, 0]⟩], [⟨2, 1, [1, 1, 1]⟩], [⟨1, 1, [0, 1]⟩]] lost =
      .error (.unsupported 3 4 ⟨1, 2⟩) := ⟨by rfl, by rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M54Combine.why?_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M54Combine.why?_none
/-- info: 'Cleap.Bridge.M54Combine.why?_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.why?_sound
/-- info: 'Cleap.Bridge.M54Combine.why?_rounding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.why?_rounding
/-- info: 'Cleap.Bridge.M54Combine.thin_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.thin_iff
/-- info: 'Cleap.Bridge.M54Combine.thin_sublist' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M54Combine.thin_sublist
/-- info: 'Cleap.Bridge.M54Combine.thin_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.thin_length
/-- info: 'Cleap.Bridge.M54Combine.clear_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M54Combine.clear_spec
/-- info: 'Cleap.Bridge.M54Combine.contradicts_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.contradicts_sound
/-- info: 'Cleap.Bridge.M54Combine.run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.run_iff
/-- info: 'Cleap.Bridge.M54Combine.run_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.run_lift
/-- info: 'Cleap.Bridge.M54Combine.run_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.run_same
/-- info: 'Cleap.Bridge.M54Combine.run_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.run_perm
/-- info: 'Cleap.Bridge.M54Combine.run_lift_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.run_lift_same
/-- info: 'Cleap.Bridge.M54Combine.run_of_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms M54Combine.run_of_run
/-- info: 'Cleap.Bridge.M54Combine.derives_iff_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M54Combine.derives_iff_visible

end Cleap.Bridge.M54Tests
