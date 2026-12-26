import Cleap.Bridge.M30Tests
import Cleap.Bridge.M56Scale
import Cleap.Bridge.M7Client

/-!
# Cleap.Bridge.M56Tests: input rows divided before the search (step M56)

doc/TASK-LEAN-AFTER-692.md M56; doc/reports/REPORT-M56.md. A row `⟨g, cs, k⟩` of guard `g` says `cs · y + k ≤ 0`, for the unknowns a, b, c in their order.
-/

open Cleap.Source (Ty Val Env Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (find seekValue)
open Cleap.Bridge.M30Tests (derivation? point? stop?)
open Cleap.Bridge.M56Scale

namespace Cleap.Bridge.M56Tests

/-! ## One row -/

/-- **Constants on both sides of a multiple**, with mixed signs. `6a ≤ 4b + k` is `3a ≤ 2b + ⌊k/2⌋`, for k = 1, 2, 3 and for -1, -2, -3. -/
theorem either_side : [-1, -2, -3, 1, 2, 3].map (fun k => primitive 2 ⟨1, [6, -4], k⟩) =
    [⟨1, [3, -2], 0⟩, ⟨1, [3, -2], -1⟩, ⟨1, [3, -2], -1⟩, ⟨1, [3, -2], 1⟩, ⟨1, [3, -2], 1⟩, ⟨1, [3, -2], 2⟩] := by decide

/-- **The constant has to go up.** `2a ≤ 1` is `a ≤ 0`. Rounded the other way it would be `a ≤ 1`, which 1 satisfies. -/
theorem rounded_down : primitive 1 ⟨1, [2], -1⟩ = ⟨1, [1], 0⟩ ∧ Con.holds ⟨1, [1], -1⟩ [1] = true ∧ Con.holds ⟨1, [2], -1⟩ [1] = false := by decide

/-- **What stays as it is**: rows without coefficients, whether they can hold or not, a divisor 1, and a row over another number of unknowns. -/
theorem kept : [⟨1, [0, 0], 6⟩, ⟨2, [0, 0], -6⟩, ⟨3, [2, 3], 5⟩, ⟨4, [2, 4, 6], 5⟩, ⟨5, [2], 5⟩].map (primitive 2) =
    [⟨1, [0, 0], 6⟩, ⟨2, [0, 0], -6⟩, ⟨3, [2, 3], 5⟩, ⟨4, [2, 4, 6], 5⟩, ⟨5, [2], 5⟩] := by decide

/-! ## An equation that no whole numbers satisfy, times any factor -/

/-- `2c·a = 2c·b + c`, as two rows. -/
def half (c : Nat) : List Con := [⟨1, [(2 * c : Nat), -(2 * c : Nat)], -c⟩, ⟨2, [-(2 * c : Nat), (2 * c : Nat)], c⟩]

theorem half_common (c : Nat) : common [((2 * c : Nat) : Int), -((2 * c : Nat) : Int)] = 2 * c := by
  show Nat.gcd ((2 * c : Nat) : Int).natAbs (Nat.gcd (-((2 * c : Nat) : Int)).natAbs 0) = 2 * c
  rw [Nat.gcd_zero_right, Int.natAbs_neg, Nat.gcd_self, Int.natAbs_natCast]

/-- **For every factor there is a derivation of three lines**: two divisions and a sum, from the original rows. -/
theorem half_excluded {c : Nat} (hc : 0 < c) : check 2 (half c) ((translation 2 (half c)).lift (together 2 0 1 1)) = none := by
  refine equation_clash (a := 1) (b := 2) (cs := [((2 * c : Nat) : Int), -((2 * c : Nat) : Int)]) (k := -c) rfl ?_ (decide_eq_true ⟨rfl, ?_⟩) ?_
  · show some _ = some _
    rw [Int.neg_neg]
    show _ = some (Con.mk 2 [-((2 * c : Nat) : Int), - -((2 * c : Nat) : Int)] c)
    rw [Int.neg_neg]
  · show 2 ≤ common [((2 * c : Nat) : Int), -((2 * c : Nat) : Int)]
    rw [half_common]; omega
  · rw [half_common]
    have h1 : -(c : Int) = c + (2 * c : Nat) * (-1) := by omega
    rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg c) (by omega)]; omega

/-- In full, for the factor 1000. The rows are named by their places in the request, and the finder needs one step and no round. -/
theorem half_thousand : derivation? (findScaled {} 2 (half 1000)).1 =
      some ⟨[⟨.div 2000 (.row 0), ([1, -1], 0)⟩, ⟨.div 2000 (.row 1), ([-1, 1], 1)⟩, ⟨.sum [(1, .line 0), (1, .line 1)], ([0, 0], 1)⟩], .line 2⟩ ∧
    (findScaled {} 2 (half 1000)).2 = ⟨0, 1, 2⟩ := by decide +kernel

/-! ## References -/

/-- `b ≤ a`, and `2a = 2b + 1` in two rows. -/
def three : List Con := [⟨1, [-1, 1], 0⟩, ⟨2, [2, -2], -1⟩, ⟨3, [-2, 2], 1⟩]

/-- Row 0 stays a row, and the others are the lines 0 and 1. -/
theorem three_sources : (translation 2 three).sources = [.row 0, .line 0, .line 1] ∧ (translation 2 three).lines = [⟨.div 2 (.row 1), ([1, -1], 0)⟩, ⟨.div 2 (.row 2), ([-1, 1], 1)⟩] := by
  decide

/-- What `lift` does, for sources without a proof. -/
def renamed (lines : List Line) (sources : List Src) (D : Derivation) : Derivation :=
  let f : Src → Src := fun
    | .row i => (sources[i]?).getD (.row i)
    | .line i => .line (lines.length + i)
    | .unknown j => .unknown j
  ⟨lines ++ D.lines.map fun l => ⟨renameRule f l.how, l.says⟩, f D.last⟩

/-- **References that are one place off**: the derivation from the divided rows is right, and with the right sources it is one from the original rows. With each source one place later
the check refuses the first line that uses one. With each line's row one place later it refuses that line. -/
theorem off_by_one :
    check 2 (scaled 2 three) (together 2 1 2 1) = none ∧ check 2 three (renamed (translation 2 three).lines [.row 0, .line 0, .line 1] (together 2 1 2 1)) = none ∧
    check 2 three (renamed (translation 2 three).lines [.line 0, .line 1, .row 0] (together 2 1 2 1)) = some (.line 2 (.differs ([-2, 2], 1))) ∧
    check 2 three (renamed [⟨.div 2 (.row 0), ([1, -1], 0)⟩, ⟨.div 2 (.row 1), ([-1, 1], 1)⟩] [.row 0, .line 0, .line 1] (together 2 1 2 1)) = some (.line 0 (.remainder 0 (-1))) := by
  decide +kernel

/-- The derivation from the divided rows isn't one from the original rows as it stands. -/
theorem not_as_it_stands : check 2 three (together 2 1 2 1) ≠ none := by decide +kernel

/-- **Lines that the end doesn't need are left out**: three rows can be divided here, and only two of them are used. -/
theorem tidied : ((translation 2 (⟨0, [4, 6], -9⟩ :: half 5)).lines.length, (derivation? (findScaled {} 2 (⟨0, [4, 6], -9⟩ :: half 5)).1).map (·.lines.length)) = (3, some 3) := by decide +kernel

/-! ## Points and stops -/

/-- **A point is one of the original rows**: `4a ≤ 4b + 2`, `6b ≤ 6a + 5`, `3 ≤ 2a`, and here 2, 2. -/
theorem same_point : point? (findScaled {} 2 [⟨1, [4, -4], -2⟩, ⟨2, [-6, 6], -5⟩, ⟨3, [-2, 0], 3⟩]).1 = some [2, 2] := by decide +kernel

/-- **A stop stays a stop.** `3a + 4b ≥ 8`, `3a + 2b ≤ 7`, `3b + 2 ≤ 5a` have no solution (`M30Tests.stops`), and the finder doesn't know, also with ten times each row. -/
theorem same_stop : stop? (findScaled {} 2 [⟨1, [-30, -40], 80⟩, ⟨2, [30, 20], -70⟩, ⟨3, [-50, 30], 20⟩]).1 = some .closed := by decide +kernel

/-- The generated request `F:1029` of step M30. Only the second row has a common divisor. -/
def lost : List Con := [⟨1, [-2, 2, 1], 3⟩, ⟨2, [-2, -2, 2], 3⟩, ⟨3, [1, -2, -1], -1⟩, ⟨4, [0, 2, -1], 3⟩, ⟨5, [-1, 2, -2], 3⟩]

/-- **The first boundary: a division can lose a point.** The finder meets points only on its way, and with the divided row it goes another way and stops. No exclusion was lost in the measurement. -/
theorem lost_point : point? (find {} 3 lost).1 = some [7, 2, 7] ∧ stop? (findScaled {} 3 lost).1 = some .closed := by decide +kernel

/-! ## The equation of a requested value -/

/-- One public number. -/
def low (n : Nat) : Env [Ty.nat] := .cons (.ofNat n) .nil

/-- `M7Client.odd` is `a + a + 1` for `lo ≤ a`. **Step M9's rows don't have its equation**, as that isn't a difference. So the finder has a point for the value 6, which says nothing. -/
theorem odd_without : (valueSystem (low 1) M7Client.odd.body (.ofNat 6)).2 = [⟨1, [-1], 1⟩] ∧ (seekValue {} (low 1) M7Client.odd.body (.ofNat 6)).1.solves = true := by decide +kernel

/-- **With the full equation, divided separately, 6 is excluded**, and 7 has the point 3. -/
theorem odd_full : ¬ Derives (low 1) M7Client.odd.body (.ofNat 6) ∧ point? (seekFull {} (low 1) M7Client.odd.body (.ofNat 7)).1 = some [3] :=
  ⟨seekFull_excl (lim := {}) (by decide +kernel) (Total.ofNat 6), by decide +kernel⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M56Scale.primitive_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.primitive_iff
/-- info: 'Cleap.Bridge.M56Scale.primitive_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.primitive_done
/-- info: 'Cleap.Bridge.M56Scale.scaled_sol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.scaled_sol
/-- info: 'Cleap.Bridge.M56Scale.linesFrom_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.linesFrom_append
/-- info: 'Cleap.Bridge.M56Scale.Translation.lift_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.Translation.lift_check
/-- info: 'Cleap.Bridge.M56Scale.translation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.translation
/-- info: 'Cleap.Bridge.M56Scale.findScaled_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.findScaled_same
/-- info: 'Cleap.Bridge.M56Scale.seekScaled_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.seekScaled_excl
/-- info: 'Cleap.Bridge.M56Scale.seekScaledValue_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.seekScaledValue_excl
/-- info: 'Cleap.Bridge.M56Scale.seekScaled_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.seekScaled_result
/-- info: 'Cleap.Bridge.M56Scale.opposite_clash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.opposite_clash
/-- info: 'Cleap.Bridge.M56Scale.equation_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.equation_kept
/-- info: 'Cleap.Bridge.M56Scale.equation_clash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.equation_clash
/-- info: 'Cleap.Bridge.M56Scale.scaled_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.scaled_value
/-- info: 'Cleap.Bridge.M56Scale.seekFull_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M56Scale.seekFull_excl

end Cleap.Bridge.M56Tests
