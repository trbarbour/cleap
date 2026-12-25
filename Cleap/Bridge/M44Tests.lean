import Cleap.Bridge.M21Client
import Cleap.Bridge.M44Scale

/-!
# Cleap.Bridge.M44Tests: a hidden unknown with mixed coefficients (step M44)

doc/TASK-LEAN-AFTER-625.md M44; doc/reports/REPORT-M44.md. In each system `a` is the first unknown, whose values are asked for. The hidden one is `t`, the
last unknown. A guard is its coefficients, in the order of the unknowns, and its constant.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff Stop
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale

namespace Cleap.Bridge.M44Tests

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- The magnitude and what is left for the others when the unknown at `i` is taken out. -/
def left (n i : Nat) (s : Guards) : Except M36Even.Stop (Nat × List Need) := (takeOutAny n i (rows n s)).map fun l => (l.magnitude, l.needs)

/-- The hidden number for the others, if what is left holds there. -/
def found (n i : Nat) (s : Guards) (y : List Nat) : Option (Option Nat) :=
  (takeOutAny n i (rows n s)).toOption.map fun l => if l.Holds y then some (l.witness y) else none

/-! ## All values of a term, with the coefficients 2 and 3 -/

/-- `2t ≤ a`, `a ≤ 3t`. -/
def halfOrThird : Guards := [([-1, 2], 0), ([1, -3], 0)]

/-- **The magnitude is 6**: the first row is taken three times, the second one twice. Step M36 alone refuses these rows for each divisor. -/
theorem halfOrThird_left : left 2 1 halfOrThird = .ok (6, [.row ([-3], 0), .parity ([2], 0) ([-3], 0)]) ∧
    [1, 2, 3, 6].map (fun d => takeOut d 2 1 (rows 2 halfOrThird)) =
      [.error (.unsupported ⟨0, 2⟩), .error (.unsupported ⟨1, -3⟩), .error (.unsupported ⟨0, 2⟩), .error (.unsupported ⟨0, 2⟩)] := ⟨by rfl, by rfl⟩

/-- **All values of the term**: each number except 1. -/
theorem halfOrThird_values (m : Nat) : Derives .nil (query 2 halfOrThird) (.ofNat m) ↔ m ≠ 1 := by
  have hn : (system (numIx .nil) 0 (query 2 halfOrThird)).1 = 2 := by decide +kernel
  obtain ⟨l, hl⟩ := takeOutAny_total (n := (system (numIx .nil) 0 (query 2 halfOrThird)).1) (i := 1) (by rw [hn]; decide) (rows 2 halfOrThird)
  rw [derives_iff_left (by decide +kernel) hl (Total.ofNat m) (PairSound.num?_ofNat m), hn]
  constructor
  · rintro ⟨ys, hy, h⟩ rfl
    match ys, hy with
    | [], _ =>
      obtain ⟨t, ht⟩ := (takeOutAny_iff hl [1]).mp h
      have h1 : (-1 : Int) * 1 + (2 * t + 0) + 0 ≤ 0 := ht ([-1, 2], 0) (.head _)
      have h2 : (1 : Int) * 1 + (-3 * t + 0) + 0 ≤ 0 := ht ([1, -3], 0) (.tail _ (.head _))
      omega
  · intro hm
    refine ⟨[], rfl, (takeOutAny_iff hl [m]).mpr ⟨(m + 2) / 3, fun r hr => ?_⟩⟩
    cases hr with
    | head => show (-1 : Int) * m + (2 * ((m + 2) / 3 : Nat) + 0) + 0 ≤ 0; omega
    | tail _ hr => cases hr with
      | head => show (1 : Int) * m + (-3 * ((m + 2) / 3 : Nat) + 0) + 0 ≤ 0; omega
      | tail _ hr => cases hr

/-! ## Mixed columns -/

/-- **1 and 2, with both signs**: `a ≤ t`, `2t ≤ b`, `t ≤ 3`, `3 ≤ 2t`. The rows with a 1 are doubled, their constants too. The result is all rows. -/
theorem ones_and_twos :
    left 3 2 [([1, 0, -1], 0), ([0, -1, 2], 0), ([0, 0, 1], -3), ([0, 0, -2], 3)] =
      .ok (2, [.row ([0, -1], 0), .row ([0, 0], -6), .row ([2, -1], 0), .row ([2, 0], -6), .row ([0, -1], 4), .row ([0, 0], -2)]) ∧
    [[0, 4], [2, 4], [3, 6], [3, 5], [0, 3], [4, 9]].map (found 3 2 [([1, 0, -1], 0), ([0, -1, 2], 0), ([0, 0, 1], -3), ([0, 0, -2], 3)]) =
      [some (some 2), some (some 2), some (some 3), some none, some none, some none] := ⟨by rfl, by decide +kernel⟩

/-- `a ≤ 2t`, `3t ≤ b`. -/
def coprime : Guards := [([1, 0, -2], 0), ([0, -1, 3], 0)]

/-- **Coprime 2 and 3**: (0, 1) and (2, 3) are allowed, and (1, 2) half way between them isn't, as `no_rows_mixed` needs it. -/
theorem coprime_points : left 3 2 coprime = .ok (6, [.row ([0, -2], 0), .parity ([3, 0], 0) ([0, -2], 0)]) ∧
    [[0, 1], [1, 2], [2, 3], [3, 5], [3, 6]].map (found 3 2 coprime) = [some (some 0), some none, some (some 1), some none, some (some 2)] :=
  ⟨by rfl, by decide +kernel⟩

/-- **The rows without remainders are too weak**: `3a ≤ 2b` holds at (1, 2). -/
theorem coprime_meet : value (meet ([3, 0], 0) ([0, -2], 0)) [1, 2] ≤ 0 ∧ ¬ ∃ t, Holds (rows 3 coprime) (insertAt 2 t [1, 2]) := by
  refine ⟨by decide, fun ⟨t, h⟩ => ?_⟩
  have h1 : (1 : Int) * 1 + (0 * 2 + (-2 * t + 0)) + 0 ≤ 0 := h ([1, 0, -2], 0) (.head _)
  have h2 : (0 : Int) * 1 + (-1 * 2 + (3 * t + 0)) + 0 ≤ 0 := h ([0, -1, 3], 0) (.tail _ (.head _))
  omega

/-- **The least common multiple, not the product**: 4 and 6 give 12. -/
theorem four_and_six : (left 2 1 [([1, -4], 0), ([-1, 6], 0)]).toOption.map (·.1) = some 12 := by rfl

/-! ## The constant is part of the row -/

/-- `3 ≤ t`, `2t ≤ 5`: no solution. -/
def tight : Guards := [([0, -1], 3), ([0, 2], -5)]

/-- Multiplies the coefficients and forgets the constant. -/
def broken (f : Nat) (r : Row) : Row := (r.1.map ((f : Int) * ·), r.2)

/-- **The negative constant takes part**, and `6 ≤ 2t ≤ 5` is refused. **With the constant left as it is**, `3 ≤ 2t ≤ 5` would let `t = 2` through, which the
original rows forbid. -/
theorem constant_scaled :
    left 2 1 tight = .ok (2, [.row ([0], -5), .row ([0], 1)]) ∧ found 2 1 tight [0] = some none ∧
    Holds [broken 2 ([0, -1], 3), ([0, 2], -5)] [0, 2] ∧ ¬ Holds (rows 2 tight) [0, 2] :=
  ⟨by rfl, by decide +kernel, by unfold Holds; decide, by unfold Holds; decide⟩

/-- **The number must be positive**: times 0 a row says nothing. That is why a row without the unknown is taken once, and not `d / 0 = 0` times. -/
theorem zero_loses : (6 / (0 : Int).natAbs = 0) ∧ factor 6 0 = 1 ∧ value (scale 0 ([0], 1)) [0] ≤ 0 ∧ ¬ value ([0], 1) [0] ≤ 0 := by decide

/-! ## Rows without the unknown, and refusals -/

/-- **A row without the unknown stays as it is**, beside a magnitude of 6. **A column of zeros** has the magnitude 1, and so have no rows at all. -/
theorem zeros :
    left 2 1 [([1, 0], -4), ([1, -2], 0), ([-1, 3], -5)] = .ok (6, [.row ([1], -4), .row ([-2], -10), .parity ([3], 0) ([-2], -10)]) ∧
    left 2 1 [([5, 0], -4)] = .ok (1, [.row ([5], -4)]) ∧ left 2 1 [] = .ok (1, []) := ⟨by rfl, by rfl, by rfl⟩

/-- **The only refusal**: no unknown has this place. -/
theorem refusal : left 2 2 halfOrThird = .error (.place 2) := by rfl

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M44Scale.scaled_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.scaled_iff
/--
info: 'Cleap.Bridge.M44Scale.common_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.common_least
/--
info: 'Cleap.Bridge.M44Scale.splits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.splits
/--
info: 'Cleap.Bridge.M44Scale.takeOutAny_total' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.takeOutAny_total
/--
info: 'Cleap.Bridge.M44Scale.takeOutAny_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.takeOutAny_iff
/--
info: 'Cleap.Bridge.M44Scale.takeOutAny_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.takeOutAny_witness
/--
info: 'Cleap.Bridge.M44Scale.takeOutAny_absent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.takeOutAny_absent
/--
info: 'Cleap.Bridge.M44Scale.no_rows_mixed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.no_rows_mixed
/--
info: 'Cleap.Bridge.M44Scale.derives_iff_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M44Scale.derives_iff_left
/--
info: 'Cleap.Bridge.M44Tests.halfOrThird_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms halfOrThird_values
/--
info: 'Cleap.Bridge.M44Tests.coprime_meet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms coprime_meet

end Cleap.Bridge.M44Tests
