import Cleap.Bridge.M42Tests
import Cleap.Bridge.M52Norm

/-!
# Cleap.Bridge.M52Tests: rows divided by their common divisor (step M52)

doc/TASK-LEAN-AFTER-654.md M52; doc/reports/REPORT-M52.md. The systems are written as in step M42's tests: a row `(cs, k)` says `cs · x + k ≤ 0`.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M42Thin (simple pointwise)
open Cleap.Bridge.M42Tests (rows plain)
open Cleap.Bridge.M52Norm

namespace Cleap.Bridge.M52Tests

/-! ## One row -/

/-- **Constants of both signs are rounded up**: `2x ≤ 3` is `x ≤ 1`, `2x ≤ -3` is `x ≤ -2`, which nothing satisfies, and `3 ≤ 2x` is `2 ≤ x`. -/
theorem constants : [([2], -3), ([2], 3), ([-2], 3), ([-2], -3), ([4, -6], -9), ([4, -6], 9), ([3, 0], -6)].map norm =
    [([1], -1), ([1], 2), ([-1], 2), ([-1], -1), ([2, -3], -4), ([2, -3], 5), ([1, 0], -2)] := by decide

/-- **Rounding down would let numbers in or keep them out.** For `2x ≤ 3` it gives `x ≤ 2`, which 2 satisfies. For `3 ≤ 2x` it gives `1 ≤ x`, which 1 satisfies. -/
theorem rounded_down : value ([1], -2) [2] ≤ 0 ∧ ¬ value ([2], -3) [2] ≤ 0 ∧ value ([-1], 1) [1] ≤ 0 ∧ ¬ value ([-2], 3) [1] ≤ 0 := by decide

/-- **All coefficients 0**: the row stays, with its constant, whether it can hold or not. -/
theorem zeros : [([0, 0], 6), ([0, 0], -6), ([0], 0), ([], 4)].map norm = [([0, 0], 6), ([0, 0], -6), ([0], 0), ([], 4)] := by decide

/-- **A row times -1 is another inequality**: `2x ≤ 3` and `3 ≤ 2x` have different normal forms, and 1 satisfies only the first. -/
theorem no_flip : norm ([2], -3) = ([1], -1) ∧ norm ([-2], 3) = ([-1], 2) ∧ value ([1], -1) [1] ≤ 0 ∧ ¬ value ([-1], 2) [1] ≤ 0 := by decide

/-- A division by a number that isn't common would lose or gain solutions: `3x + 2y ≤ 5` by 2 isn't `x + y ≤ 2`. So 1 stays 1. -/
theorem not_common : norm ([3, 2], -5) = ([3, 2], -5) ∧ value ([1, 1], -2) [2, 0] ≤ 0 ∧ ¬ value ([3, 2], -5) [2, 0] ≤ 0 := by decide

/-! ## Several rows -/

/-- **Duplicates that differ by a factor**: `x + y ≤ 3`, `2x + 2y ≤ 7` and `3x + 3y ≤ 9` are one row. `pointwise` keeps two of them. -/
theorem duplicate_normals :
    (normal pointwise).clean [([1, 1], -3), ([2, 2], -7), ([3, 3], -9)] = [([1, 1], -3)] ∧
    (normal simple).clean [([1, 1], -3), ([2, 2], -7), ([3, 3], -9)] = [([1, 1], -3)] ∧
    pointwise.clean [([1, 1], -3), ([2, 2], -7), ([3, 3], -9)] = [([1, 1], -3), ([2, 2], -7), ([3, 3], -9)] := by decide

/-- **Bounds that contradict each other stay**: `2x ≤ 3` with `3 ≤ 2x`. Afterwards they say `x ≤ 1` and `2 ≤ x`. The contradiction is there for whole numbers only: 3/2
satisfied the rows, and no fraction satisfies them now. -/
theorem incompatible : (normal pointwise).clean [([2], -3), ([-2], 3)] = [([1], -1), ([-1], 2)] ∧ ∀ y, ¬ Holds [([2], -3), ([-2], 3)] y := by
  refine ⟨by decide, fun y h => ?_⟩
  have h1 : value ([2], -3) y ≤ 0 := h _ (.head _)
  have h2 : value ([-2], 3) y ≤ 0 := h _ (.tail _ (.head _))
  match y with
  | [] => exact absurd h2 (by decide)
  | x :: _ =>
    have h1 : 2 * (x : Int) + 0 + -3 ≤ 0 := h1
    have h2 : -2 * (x : Int) + 0 + 3 ≤ 0 := h2
    omega

/-- **`4 ≤ 0` isn't made smaller, and stays** beside a row that always holds. -/
theorem contradiction : (normal pointwise).clean [([0, 0], 4), ([-2, 0], -1), ([0, 0], -4)] = [([0, 0], 4)] := by decide

/-! ## A normal form of a row isn't one of a set of solutions -/

/-- **One row**: `0 ≤ x` and `0 ≤ x + 1` are both in normal form, and all natural numbers satisfy both. -/
theorem row_not_set : norm ([-1], 0) = ([-1], 0) ∧ norm ([-1], -1) = ([-1], -1) ∧ ∀ x : Nat, value ([-1], 0) [x] ≤ 0 ∧ value ([-1], -1) [x] ≤ 0 :=
  ⟨by decide, by decide, fun x => ⟨by show -1 * (x : Int) + 0 + 0 ≤ 0; omega, by show -1 * (x : Int) + 0 + -1 ≤ 0; omega⟩⟩

/-- `x ≤ y`, `y ≤ z`; the longer list has `x ≤ z` too. -/
def chain : List Row := [([1, -1, 0], 0), ([0, 1, -1], 0)]
def longer : List Row := ([1, 0, -1], 0) :: chain

/-- **Two lists**: neither cleaner changes either of them, and they have the same solutions. -/
theorem lists_not_sets : (around pointwise).clean chain = chain ∧ (around pointwise).clean longer = longer ∧
    ∀ x y z : Nat, Holds longer [x, y, z] ↔ Holds chain [x, y, z] := by
  refine ⟨by decide, by decide, fun x y z => ⟨fun h r hr => h r (.tail _ hr), fun h => ?_⟩⟩
  refine List.forall_mem_cons.mpr ⟨?_, h⟩
  have h1 : 1 * (x : Int) + (-1 * (y : Int) + (0 * (z : Int) + 0)) + 0 ≤ 0 := h _ (.head _)
  have h2 : 0 * (x : Int) + (1 * (y : Int) + (-1 * (z : Int) + 0)) + 0 ≤ 0 := h _ (.tail _ (.head _))
  show 1 * (x : Int) + (0 * (y : Int) + (-1 * (z : Int) + 0)) + 0 ≤ 0
  omega

/-- The order of equal bounds doesn't matter, but which of two rows is named first decides the order of what is left. So the list isn't a normal form either. -/
theorem order_left : (normal simple).clean [([2, 0], -2), ([0, 2], -2)] = [([1, 0], -1), ([0, 1], -1)] ∧
    (normal simple).clean [([0, 2], -2), ([2, 0], -2)] = [([0, 1], -1), ([1, 0], -1)] := by decide

/-! ## Several eliminations -/

/-- What a run shows: the last rows, and the numbers of rows as made and as left. Or why it stopped. -/
def shown (R : Cleaner) (n : Nat) (order : List Nat) (s : Guards) (limit : Nat := 200) : Except M35Chain.Stop (List Row × List (Nat × Nat)) :=
  (run R limit n order (rows n s)).map fun r => (r.out, r.counts)

/-- `t ≤ a`, `2 ≤ t`, and `2t ≤ 2b + 1`, which is `t ≤ b`. Unknowns: `a`, `t`, `b`. -/
def even : Guards := [([-1, 1, 0], 0), ([0, -1, 0], 2), ([0, 2, -2], -1)]

/-- **An order that only a division lets through.** -/
theorem even_ends : (shown (ofRule pointwise) 3 [1, 2] even) = .error (.unsupported 1 0 ⟨2, 2⟩) ∧
    (shown (normal pointwise) 3 [1, 2] even) = .ok ([([-1], 2)], [(3, 3), (4, 2), (1, 1)]) := ⟨by rfl, by rfl⟩

/-- **All values of the term**, by the theorem for every cleaner. -/
theorem even_values (m : Nat) : Derives .nil (query 3 even) (.ofNat m) ↔ 2 ≤ m := by
  have hn : (system (numIx .nil) 0 (query 3 even)).1 = 3 := by decide +kernel
  have hs : (run (normal pointwise) 200 (system (numIx .nil) 0 (query 3 even)).1 [1, 2] (rows 3 even)).map (·.out) = .ok [([-1], 2)] := by rfl
  cases hr : run (normal pointwise) 200 (system (numIx .nil) 0 (query 3 even)).1 [1, 2] (rows 3 even) with
  | error _ => rw [hr] at hs; cases hs
  | ok r =>
    rw [hr] at hs
    have ho : r.out = [([-1], 2)] := Except.ok.inj hs
    rw [derives_iff_visible (by decide +kernel) hr (by decide +kernel) (Total.ofNat m) (PairSound.num?_ofNat m), hn, ho]
    constructor
    · rintro ⟨ys, hl, h⟩
      match ys, hl with
      | [], _ =>
        have : (-1 : Int) * m + 0 + 2 ≤ 0 := h _ (.head _)
        omega
    · intro hm
      exact ⟨[], rfl, M42Thin.holds_cons.mpr ⟨by show (-1 : Int) * m + 0 + 2 ≤ 0; omega, nofun⟩⟩

/-- `3 ≤ 2a`, and `3 ≤ 2a + 3t`, which follows from it. -/
def spoiled : Guards := [([-2, 0], 3), ([-2, -3], 3)]

/-- **A division can spoil a comparison.** The first row becomes `2 ≤ a`, and then its coefficient -1 is larger than -2, but its constant 2 is smaller than 3. So the second row
stays, and its -3 stops the driver. Without the division, or with a comparison before it, the order ends. -/
theorem spoiled_stops : (shown (ofRule pointwise) 2 [1] spoiled) = .ok ([([-2], 3)], [(2, 1), (1, 1)]) ∧
    (shown (normal pointwise) 2 [1] spoiled) = .error (.unsupported 1 0 ⟨1, -3⟩) ∧
    (shown (around pointwise) 2 [1] spoiled) = .ok ([([-1], 2)], [(2, 1), (1, 1)]) := ⟨by rfl, by rfl, by rfl⟩

/-- Request `M:80` of step M35. -/
def eighty : Guards := [([-1, 0, 0, 0, -1], 0), ([1, -1, 1, 0, 0], 0), ([0, -1, -1, 0, 1], -3), ([0, -1, 0, 1, 0], -1), ([1, 1, -1, 0, 0], -2), ([1, 0, 1, -1, -1], 2)]

/-- **A comparison before each division isn't always enough**: here a row that was divided after one link would have been needed undivided after the next. -/
theorem eighty_stops : (shown (ofRule pointwise) 5 [1, 4, 3, 2] eighty).toOption.isSome = true ∧
    (shown (around pointwise) 5 [1, 4, 3, 2] eighty) = .error (.unsupported 2 3 ⟨1, -2⟩) := ⟨by rfl, by rfl⟩

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M52Norm.norm_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.norm_iff
/-- info: 'Cleap.Bridge.M52Norm.norm_idem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.norm_idem
/-- info: 'Cleap.Bridge.M52Norm.norm_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.norm_scale
/-- info: 'Cleap.Bridge.M52Norm.norm_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.norm_sign
/-- info: 'Cleap.Bridge.M52Norm.norm_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.norm_zero
/-- info: 'Cleap.Bridge.M52Norm.norm_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.norm_unit
/-- info: 'Cleap.Bridge.M52Norm.run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.run_iff
/-- info: 'Cleap.Bridge.M52Norm.run_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.run_lift
/-- info: 'Cleap.Bridge.M52Norm.run_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.run_same
/-- info: 'Cleap.Bridge.M52Norm.run_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.run_perm
/-- info: 'Cleap.Bridge.M52Norm.run_lift_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.run_lift_same
/-- info: 'Cleap.Bridge.M52Norm.run_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.run_of_run
/-- info: 'Cleap.Bridge.M52Norm.derives_iff_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M52Norm.derives_iff_visible

end Cleap.Bridge.M52Tests
