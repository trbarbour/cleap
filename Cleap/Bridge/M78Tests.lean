import Cleap.Bridge.M42Tests
import Cleap.Bridge.M78Compare

/-!
# Cleap.Bridge.M78Tests: rows compared whatever positive factor they carry (step M78)

doc/TASK-LEAN-AFTER-754.md M78; doc/reports/REPORT-M78.md. A row `(cs, k)` says `cs · x + k ≤ 0`, as in steps M42 and M52.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M42Tests (rows)
open Cleap.Bridge.M42Thin (Rule negative negative_ok pointwise)
open Cleap.Bridge.M44Scale (scale)
open Cleap.Bridge.M52Norm
open Cleap.Bridge.M78Compare

namespace Cleap.Bridge.M78Tests

/-! ## Two rows -/

/-- **A factor that is needed**: `2 ≤ a` covers `3 ≤ 2a + 3t`, since twice the first row is `4 ≤ 2a`. Step M42's comparison doesn't see it. The other way it isn't true. -/
theorem needs_factor : covers ([-1, 0], 2) ([-2, -3], 3) = true ∧ pointwise.from_ ([-1, 0], 2) ([-2, -3], 3) = false ∧ covers ([-2, -3], 3) ([-1, 0], 2) = false ∧
    factor ([-1, 0], 2) ([-2, -3], 3) = (2, 1) := by decide

/-- A factor that isn't a whole number: `2x ≤ 3y` covers `3x ≤ 5y`, with 3/2. -/
theorem fraction : covers ([2, -3], 0) ([3, -5], 0) = true ∧ factor ([2, -3], 0) ([3, -5], 0) = (3, 2) ∧ covers ([3, -5], 0) ([2, -3], 0) = false := by decide

/-- **Factors change nothing**, also in rows without coefficients. -/
theorem factors_silent (m m' : Nat) (hm : 0 < m) (hm' : 0 < m') (s r : Row) : covers (scale m s) (scale m' r) = covers s r :=
  (covers_scale_left hm s _).trans (covers_scale_right hm' s r)

/-- **Rows without coefficients**: only the sign of the constant matters. `2 ≤ 0` covers everything, and any row covers `-1 ≤ 0`. -/
theorem zeros : covers ([0, 0], -3) ([0, 0], -1) = true ∧ covers ([0, 0], 2) ([0, 0], 7) = true ∧ covers ([0, 0], 2) ([1, 0], 7) = true ∧
    covers ([1, 0], 0) ([0, 0], -1) = true ∧ covers ([0, 0], -3) ([0, 0], 1) = false ∧ covers ([0, 0], -3) ([1, 0], -1) = false := by decide

/-- **Opposite directions** never cover each other: `x ≤ y` and `y ≤ x`, or `x ≤ 3` and `3 ≤ x`. -/
theorem opposite : covers ([1, -1], 0) ([-1, 1], 0) = false ∧ covers ([-1, 1], 0) ([1, -1], 0) = false ∧ covers ([1], -3) ([-1], 3) = false ∧ covers ([-1], 3) ([1], -3) = false := by decide

/-- **Bounds with the same whole numbers**: `2x ≤ 3` and `x ≤ 1`. The first doesn't cover the second, as 3/2 shows. After the division they are one row. -/
theorem same_points : covers ([2], -3) ([1], -1) = false ∧ covers ([1], -1) ([2], -3) = true ∧ norm ([2], -3) = norm ([1], -1) ∧
    cleaner.clean [([2], -3), ([1], -1)] = [([1], -1)] ∧ cleaner.clean [([1], -1), ([2], -3)] = [([1], -1)] := by decide

/-- Three rows with proportional coefficients: the best bound is left, `x + y ≤ 2`. -/
theorem proportional : cleaner.clean [([1, 1], -3), ([2, 2], -5), ([3, 3], -10), ([-1, -1], 2)] = [([2, 2], -5), ([-1, -1], 2)].map norm := by decide

/-- **The comparison is one over fractions.** Whole numbers with `3x + 2y ≤ 5` have `x + y ≤ 2`, and both rows stay. -/
theorem not_all : covers ([3, 2], -5) ([1, 1], -2) = false ∧ cleaner.clean [([3, 2], -5), ([1, 1], -2)] = [([3, 2], -5), ([1, 1], -2)] ∧
    ∀ x y : Nat, value ([3, 2], -5) [x, y] ≤ 0 → value ([1, 1], -2) [x, y] ≤ 0 := by
  refine ⟨by decide, by decide, fun x y h => ?_⟩
  have h : 3 * (x : Int) + (2 * (y : Int) + 0) + -5 ≤ 0 := h
  show 1 * (x : Int) + (1 * (y : Int) + 0) + -2 ≤ 0
  omega

/-! ## Chains -/

/-- The rows at the end and the numbers of rows, or why the driver stops. -/
def shown (R : Cleaner) (n : Nat) (order : List Nat) (rows : List Row) : Except M35Chain.Stop (List Row × List (Nat × Nat)) :=
  (run R 200 n order rows).map fun r => (r.out, r.counts)

/-- **Step M52's two examples of a division that spoils a comparison.** Both come to the end now. -/
def spoiled : Guards := [([-2, 0], 3), ([-2, -3], 3)]
def eighty : Guards := [([-1, 0, 0, 0, -1], 0), ([1, -1, 1, 0, 0], 0), ([0, -1, -1, 0, 1], -3), ([0, -1, 0, 1, 0], -1), ([1, 1, -1, 0, 0], -2), ([1, 0, 1, -1, -1], 2)]

theorem spoiled_ends : shown (normal pointwise) 2 [1] spoiled = .error (.unsupported 1 0 ⟨1, -3⟩) ∧ shown cleaner 2 [1] spoiled = .ok ([([-1], 2)], [(2, 1), (1, 1)]) :=
  ⟨by rfl, by rfl⟩

theorem eighty_ends : shown (around pointwise) 5 [1, 4, 3, 2] eighty = .error (.unsupported 2 3 ⟨1, -2⟩) ∧
    shown cleaner 5 [1, 4, 3, 2] eighty = .ok ([([1], -1)], [(6, 5), (5, 4), (4, 2), (2, 1), (1, 1)]) := ⟨by rfl, by rfl⟩

/-! ## Rows that say the same -/

/-- `x + 2t ≤ 0` and `x + t ≤ 0`: both say that all numbers are 0, and they aren't proportional. -/
def tied : List Row := [([1, 2], 0), ([1, 1], 0)]

/-- The comparison without a decision between rows that say the same. It is a rule like the others. -/
def undecided : Rule := ⟨negative, covers, negative_ok, fun h => covers_ok (covers_iff.mp h)⟩

/-- **Then the order of the rows decides whether the chain ends.** The row that comes last stays, and a 2 stops the driver. -/
theorem order_matters : (shown (normal undecided) 2 [1] tied).toOption = some ([([1], 0)], [(2, 1), (1, 1)]) ∧
    (shown (normal undecided) 2 [1] tied.reverse).toOption = none := ⟨by rfl, by rfl⟩

/-- **With `first` it doesn't**: the row with the smaller coefficients stays. -/
theorem order_silent : shown cleaner 2 [1] tied = .ok ([([1], 0)], [(2, 1), (1, 1)]) ∧ shown cleaner 2 [1] tied.reverse = .ok ([([1], 0)], [(2, 1), (1, 1)]) := ⟨by rfl, by rfl⟩

/-- `spoiled` in another order, with factors and a repetition. -/
def changed : List Row := [([-6, -9], 9), ([-2, 0], 3), ([-10, 0], 15), ([-2, -3], 3)]

/-- **By the theorem**: `changed` ends since `spoiled` does, with the same numbers of rows. Nothing is computed for `changed` but the divided rows. -/
theorem changed_ends : ∃ r : Result cleaner changed, run cleaner 200 2 [1] changed = .ok r ∧ r.chain.counts = [(1, 1)] ∧ r.out.Perm [([-1], 2)] := by
  have hs : (run cleaner 200 2 [1] spoiled).map (fun r => (r.out, r.chain.counts)) = .ok ([([-1], 2)], [(1, 1)]) := by rfl
  cases hr : run cleaner 200 2 [1] spoiled with
  | error _ => rw [hr] at hs; cases hs
  | ok r =>
    rw [hr] at hs
    have hs : (r.out, r.chain.counts) = ([([-1], 2)], [(1, 1)]) := Except.ok.inj hs
    have e : ∀ q, q ∈ spoiled.map norm ↔ q ∈ changed.map norm := fun q => by
      rw [show spoiled.map norm = [([-1, 0], 2), ([-2, -3], 3)] by decide, show changed.map norm = [([-2, -3], 3), ([-1, 0], 2), ([-1, 0], 2), ([-2, -3], 3)] by decide]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h) <;> simp only [h, true_or, or_true]
      · rintro (h | h | h | h) <;> simp only [h, true_or, or_true]
    obtain ⟨r', h1, h2, h3⟩ := run_same_rows e hr
    exact ⟨r', h1, h2.trans (congrArg Prod.snd hs), h3.trans (.of_eq (congrArg Prod.fst hs))⟩

/-- **A limit on rows** is met or not in both. The same rows with limit 0 are refused, since one row is made. -/
theorem limited : (run cleaner 0 2 [1] spoiled).map (·.out) = .error (.rows 1 0 1) ∧ (run cleaner 0 2 [1] changed).map (·.out) = .error (.rows 1 0 1) := ⟨by rfl, by rfl⟩

/-- **An order that is lost**: request `N:1380` of step M35, which has no solution. After the first link one row covers all others, `x + 2y + z + 2 ≤ 0`, and nothing satisfies
it. It stays with its 2, and that stops the driver at `y`. Step M52 keeps other rows and comes to the end. -/
def lost : List Row := [([0, 1, 1, 0, 1], -1), ([-1, -1, 1, 0, 0], -1), ([1, 1, -1, 0, 0], 3), ([1, 1, 0, -1, 0], -3), ([0, -1, 0, 1, 1], 3), ([0, -1, 0, 1, 0], 2), ([1, 0, 1, 0, -1], -2)]

theorem lost_stops : (shown (around pointwise) 5 [2, 3, 4, 1] lost).toOption.map (·.1) = some [([1], 2)] ∧
    shown cleaner 5 [2, 3, 4, 1] lost = .error (.unsupported 1 3 ⟨0, 2⟩) ∧ (shown cleaner 5 [2, 3, 4] lost).toOption.map (·.1) = some [([1, 2], 2)] ∧
    impossible ([1, 2], 2) = true := ⟨by rfl, by rfl, by rfl, by rfl⟩

/-! ## The original term -/

/-- **The values of a term**, from the chain of `spoiled`: `a` with `3 ≤ 2a` and `3 ≤ 2a + 3t`. They are the numbers from 2 on. -/
theorem spoiled_values (m : Nat) : Derives .nil (query 2 spoiled) (.ofNat m) ↔ 2 ≤ m := by
  have hn : (system (numIx .nil) 0 (query 2 spoiled)).1 = 2 := by decide +kernel
  have hs : (run cleaner 200 (system (numIx .nil) 0 (query 2 spoiled)).1 [1] (rows 2 spoiled)).map (·.out) = .ok [([-1], 2)] := by rfl
  cases hr : run cleaner 200 (system (numIx .nil) 0 (query 2 spoiled)).1 [1] (rows 2 spoiled) with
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

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M78Compare.covers_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.covers_ok
/-- info: 'Cleap.Bridge.M78Compare.covers_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.covers_iff
/-- info: 'Cleap.Bridge.M78Compare.covers_scale_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.covers_scale_left
/-- info: 'Cleap.Bridge.M78Compare.covers_scale_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.covers_scale_right
/-- info: 'Cleap.Bridge.M78Compare.covers_of_pointwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.covers_of_pointwise
/-- info: 'Cleap.Bridge.M78Compare.norm_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.norm_same
/-- info: 'Cleap.Bridge.M78Compare.scaled_ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.scaled_ordered
/-- info: 'Cleap.Bridge.M78Compare.mem_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.mem_clean
/-- info: 'Cleap.Bridge.M78Compare.clean_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.clean_perm
/-- info: 'Cleap.Bridge.M78Compare.run_same_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.run_same_rows
/-- info: 'Cleap.Bridge.M78Compare.scale_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.scale_same
/-- info: 'Cleap.Bridge.M78Compare.cleaner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M78Compare.cleaner
/-- info: 'Cleap.Bridge.M78Tests.changed_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms changed_ends
/-- info: 'Cleap.Bridge.M78Tests.spoiled_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms spoiled_values
/-- info: 'Cleap.Bridge.M78Tests.not_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_all

end Cleap.Bridge.M78Tests
