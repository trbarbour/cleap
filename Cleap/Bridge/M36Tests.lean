import Cleap.Bridge.M21Client
import Cleap.Bridge.M36Even

/-!
# Cleap.Bridge.M36Tests: a hidden unknown with the coefficients 0, 2 and -2 (step M36)

doc/TASK-LEAN-AFTER-588.md M36; doc/reports/REPORT-M36.md. In each system `a` is the first unknown, whose values are asked for. The hidden one is `t`, the
last unknown. A guard is its coefficients, in the order of the unknowns, and its constant.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding split split_iff project_iff
open Cleap.Bridge.M36Even

namespace Cleap.Bridge.M36Tests

abbrev Out := Except M36Even.Stop

def rows (n : Nat) (s : Guards) : List Row := rowsOf (system (numIx .nil) 0 (query n s)).2

/-- What is left for the others when the unknown at `i` is taken out. -/
def left (n i : Nat) (s : Guards) (d : Nat := 2) : Out (List Need) := (takeOut d n i (rows n s)).map (needs d)

/-- The hidden number for the others, if the needs hold there. -/
def found (n i : Nat) (s : Guards) (y : List Nat) (d : Nat := 2) : Option (Option Nat) :=
  (takeOut d n i (rows n s)).toOption.map fun p => if AllHold d (needs d p) y then some (witness d p y) else none

/-! ## Rounding -/

/-- **Constants below zero are rounded up too**, towards zero, and multiples of the divisor stay. -/
theorem rounded : [-4, -3, -2, -1, 0, 1, 2, 3].map (ceil 2) = [-2, -1, -1, 0, 0, 1, 1, 2] ∧ [-4, -3, -2, 2, 3, 4].map (ceil 3) = [-1, -1, 0, 1, 1, 2] :=
  ⟨by decide, by decide⟩

/-! ## A term with infinitely many values and as many gaps -/

/-- `a = 2t`. -/
def doubled : Guards := [([1, -2], 0), ([-1, 2], 0)]

theorem doubled_left : left 2 1 doubled = .ok [.row ([-1], 0), .parity ([1], 0) ([-1], 0)] := by rfl

/-- **All values of the term**: exactly the even numbers. Step M29 refuses this system, and no finite table has all of these values. -/
theorem doubled_values (m : Nat) : Derives .nil (query 2 doubled) (.ofNat m) ↔ ∃ t, m = 2 * t := by
  have hp : takeOut 2 (system (numIx .nil) 0 (query 2 doubled)).1 1 (rowsOf (system (numIx .nil) 0 (query 2 doubled)).2) =
      .ok ⟨[], [([1], 0)], [([-1], 0)]⟩ := by rfl
  have hn : (system (numIx .nil) 0 (query 2 doubled)).1 = 2 := by decide +kernel
  rw [derives_iff_needs (by decide +kernel) hp (Total.ofNat m) (PairSound.num?_ofNat m), hn]
  constructor
  · rintro ⟨ys, hl, h⟩
    match ys, hl with
    | [], _ =>
      obtain ⟨t, h1, h2⟩ := (parity_iff Nat.two_pos).mp (h (.parity ([1], 0) ([-1], 0)) (.tail _ (.head _)))
      have h1 : (1 : Int) * m + 0 + 0 ≤ 2 * t := h1
      have h2 : (-1 : Int) * m + 0 + 0 + 2 * t ≤ 0 := h2
      exact ⟨t.toNat, by omega⟩
  · rintro ⟨t, rfl⟩
    refine ⟨[], rfl, fun q hq => ?_⟩
    cases hq with
    | head => show (-1 : Int) * (2 * t : Nat) + 0 + 0 ≤ 0; omega
    | tail _ hq => cases hq with
      | head =>
        exact (parity_iff Nat.two_pos).mpr
          ⟨t, show (1 : Int) * (2 * t : Nat) + 0 + 0 ≤ 2 * t by omega, show (-1 : Int) * (2 * t : Nat) + 0 + 0 + 2 * t ≤ 0 by omega⟩
      | tail _ hq => cases hq

/-! ## Two bounds from the others -/

/-- `a ≤ 2t ≤ b`. -/
def between : Guards := [([1, 0, -2], 0), ([0, -1, 2], 0)]

/-- **1 and 1 are refused**, and so is each pair of equal odd numbers. With a distance of one there is always an even number. -/
theorem between_points :
    left 3 2 between = .ok [.row ([0, -1], 0), .parity ([1, 0], 0) ([0, -1], 0)] ∧
    ([[1, 1], [0, 0], [2, 2], [3, 3], [1, 2], [2, 3], [3, 4], [2, 1]].map (found 3 2 between)) =
      [some none, some (some 0), some (some 1), some none, some (some 1), some (some 1), some (some 2), some none] := ⟨by rfl, by decide +kernel⟩

/-- **The row of step M29 is too weak here**: `a ≤ b` holds at (1, 1), which has no solution. -/
theorem between_meet : value (meet ([1, 0], 0) ([0, -1], 0)) [1, 1] ≤ 0 ∧ ¬ ∃ t, Holds (rows 3 between) (insertAt 2 t [1, 1]) := by
  refine ⟨by decide, fun ⟨t, h⟩ => ?_⟩
  have h1 : (1 : Int) * 1 + (0 * 1 + (-2 * t + 0)) + 0 ≤ 0 := h ([1, 0, -2], 0) (.head _)
  have h2 : (0 : Int) * 1 + (-1 * 1 + (2 * t + 0)) + 0 ≤ 0 := h ([0, -1, 2], 0) (.tail _ (.head _))
  omega

/-- **The four cases of the remainders**: with `a` odd the constant grows by one, and only then. With both odd the row says that the half of `a` is below
that of `b`, so equal ones are out. -/
theorem between_cases :
    (classes 2 2).map (fun c => (c, (Need.parity ([1, 0], 0) ([0, -1], 0)).fixed 2 c)) =
      [([0, 0], ([2, -2], 0)), ([0, 1], ([2, -2], -1)), ([1, 0], ([2, -2], 2)), ([1, 1], ([2, -2], 1))] := by decide +kernel

/-! ## Constants with a remainder -/

/-- `4b - 3 ≤ 2t ≤ a`: **one bound is a multiple of 2 but for its constant**, and the result is the row `4b - 2 ≤ a`. No case of its own is needed. -/
theorem rounded_row : left 3 2 [([0, 4, -2], -3), ([-1, 0, 2], 0)] = .ok [.row ([-1, 0], 0), .row ([-1, 4], -2)] := by rfl

/-- `a ≤ 2t ≤ 4b + 3`, the same on the other side: `a ≤ 4b + 2`. -/
theorem rounded_upper : left 3 2 [([1, 0, -2], 0), ([0, -4, 2], -3)] = .ok [.row ([0, -4], -3), .row ([1, -4], -2)] := by rfl

/-- `a - 3 ≤ 2t ≤ a - 3`: the odd numbers from 3 on. The negative constant counts at 1: `2t ≤ -2` has no natural number. -/
theorem shifted : [0, 1, 2, 3, 4, 5].map (fun a => found 2 1 [([1, -2], -3), ([-1, 2], 3)] [a]) =
    [some none, some none, some none, some (some 0), some none, some (some 1)] := by decide +kernel

/-! ## Bounds that are missing, and bounds in conflict -/

/-- **No upper bound**: nothing is asked of the others. The witness is the least one. -/
theorem no_upper : left 2 1 [([1, -2], 0), ([0, -2], 5)] = .ok [] ∧ found 2 1 [([1, -2], 0), ([0, -2], 5)] [1] = some (some 3) ∧
    found 2 1 [([1, -2], 0), ([0, -2], 5)] [9] = some (some 5) := ⟨by rfl, by decide +kernel, by decide +kernel⟩

/-- **No lower bound**: zero is one, and the witness. So `2t ≤ a - 1` asks for `1 ≤ a`. -/
theorem no_lower : left 2 1 [([-1, 2], 1)] = .ok [.row ([-1], 1)] ∧ [0, 1, 7].map (fun a => found 2 1 [([-1, 2], 1)] [a]) = [some none, some (some 0), some (some 0)] :=
  ⟨by rfl, by decide +kernel⟩

/-- **A hidden unknown in no row**, and no rows at all. -/
theorem absent : left 2 1 [([1, 0], -4)] = .ok [.row ([1], -4)] ∧ left 2 1 [] = .ok [] := ⟨by rfl, by rfl⟩

/-- **Rows in conflict**: `3 ≤ 2t ≤ 3` has a solution in fractions, and each row has one alone. The two together give the false row `1 ≤ 0`. -/
theorem conflict : left 2 1 [([0, -2], 3), ([0, 2], -3)] = .ok [.row ([0], -3), .row ([0], 1)] ∧
    (∀ a, ¬ ∃ t, Holds (rows 2 [([0, -2], 3), ([0, 2], -3)]) (insertAt 1 t [a])) := by
  refine ⟨by rfl, fun a h => ?_⟩
  have := (takeOut_iff (p := ⟨[], [([0], 3)], [([0], -3)]⟩) (d := 2) (n := 2) rfl [a]).mpr h (.row ([0], 1)) (.tail _ (.head _))
  have : (0 : Int) * a + 0 + 1 ≤ 0 := this
  omega

/-- **Several rows share one witness**: `a ≤ 2t`, `3 ≤ 2t`, `2t ≤ b`, `2t ≤ 7`. -/
theorem shared : ([[0, 3], [0, 4], [5, 6], [7, 9]].map (found 3 2 [([1, 0, -2], 0), ([0, 0, -2], 3), ([0, -1, 2], 0), ([0, 0, 2], -7)])) =
    [some none, some (some 2), some (some 3), some none] := by decide +kernel

/-! ## Refusals -/

/-- **Other coefficients are refused**, with the row: 1 and 3, also beside a 2. So are a place that isn't there and the divisor 0. -/
theorem refusals :
    left 2 1 [([1, -2], 0), ([-1, 1], 0)] = .error (.unsupported ⟨1, 1⟩) ∧ left 2 1 [([1, -3], 0)] = .error (.unsupported ⟨0, -3⟩) ∧
    left 2 2 doubled = .error (.place 2) ∧ left 2 1 doubled 0 = .error .divisorZero := ⟨by rfl, by rfl, by rfl, by rfl⟩

/-- **The rounding is by the coefficient**: `a = 3t` with the divisor 3 has the multiples of 3. -/
theorem thirds : (List.range 7).map (fun a => found 2 1 [([1, -3], 0), ([-1, 3], 0)] [a] 3) =
    [some (some 0), some none, some none, some (some 1), some none, some none, some (some 2)] := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M36Even.project_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M36Even.project_iff
/--
info: 'Cleap.Bridge.M36Even.takeOut_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M36Even.takeOut_iff
/--
info: 'Cleap.Bridge.M36Even.At.witness_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M36Even.At.witness_least
/--
info: 'Cleap.Bridge.M36Even.no_rows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M36Even.no_rows
/--
info: 'Cleap.Bridge.M36Even.empty_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M36Even.empty_iff
/--
info: 'Cleap.Bridge.M36Even.classes_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M36Even.classes_length
/--
info: 'Cleap.Bridge.M36Even.derives_iff_needs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M36Even.derives_iff_needs
/--
info: 'Cleap.Bridge.M36Tests.doubled_values' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms doubled_values
/--
info: 'Cleap.Bridge.M36Tests.between_meet' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms between_meet
/--
info: 'Cleap.Bridge.M36Tests.conflict' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms conflict

end Cleap.Bridge.M36Tests
