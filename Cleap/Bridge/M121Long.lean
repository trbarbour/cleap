import Cleap.Bridge.M23Round

/-!
# Cleap.Bridge.M121Long: two applications whose derivations have fifty lines or more (step M121, an experiment)

doc/TASK-LEAN-AFTER-976.md M121; doc/reports/REPORT-M121.md. The requests are given as rows, and the derivations by functions of the problem. No command uses this. Step M23's `check` is the only judge.

* **Batches.** A bakery sells what it bakes on the same day, in whole batches of `size` pieces. The demand of each day is known, and the oven has time for a number of batches in all. Each day is rounded up by itself, and
  the sum shows that the time isn't enough. In fractions of a batch it can be enough. So the derivation has one line for each day, and one for the sum.
* **Exams.** Of `slots + 1` exams each clashes with every other one, and there are `slots` slots. A user writes one guard for each clash and slot. For each slot the derivation goes from two exams to three, to four, and so on:
  at most one of them is in the slot.
-/

namespace Cleap.Bridge.M121Long

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round

/-- A row over `n` unknowns. -/
def row (n : Nat) (f : Nat → Int) (k : Int) : Row := ((List.range n).map f, k)
def con (r : Row) : Con := ⟨0, r.1, r.2⟩

/-! ## Batches -/

/-- `demand[i] ≤ size · yᵢ` for each day, and `Σ y ≤ time`. -/
def batches (size : Nat) (demand : List Nat) (time : Nat) : List Con :=
  (demand.zipIdx.map fun (d, i) => con (row demand.length (fun j => if j = i then -(size : Int) else 0) d)) ++ [con (row demand.length (fun _ => 1) (-(time : Int)))]

/-- The whole batches that a demand needs. -/
def whole (size d : Nat) : Nat := (d + size - 1) / size

/-- One division for each day, then the sum with the last guard. -/
def baked (size : Nat) (demand : List Nat) (time : Nat) : Derivation :=
  let n := demand.length
  ⟨(demand.zipIdx.map fun (d, i) => ⟨.div size (.row i), row n (fun j => if j = i then -1 else 0) (whole size d)⟩) ++
    [⟨.sum ((1, .row n) :: (List.range n).map fun i => (1, .line i)), row n (fun _ => 0) (((demand.map (whole size)).sum : Nat) - (time : Int))⟩], .line n⟩

/-- **As many lines as days, and one.** -/
theorem baked_lines (size : Nat) (demand : List Nat) (time : Nat) : (baked size demand time).lines.length = demand.length + 1 := by
  simp [baked]

/-! ## Exams

Unknown `e · slots + t` is 1 where the exam `e` is in the slot `t`. -/

/-- The pairs `(a, b)` with `a < b < n`. -/
def pairs (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun b => (List.range b).map fun a => (a, b)

/-- One for `es` in the slot `t`, `c` each. -/
def among (slots t : Nat) (c : Int) (es : Nat → Bool) (k : Int) : Row :=
  row ((slots + 1) * slots) (fun j => if j % slots = t ∧ es (j / slots) then c else 0) k

/-- Each exam has a slot, and no two share one. -/
def exams (slots : Nat) : List Con :=
  ((List.range (slots + 1)).map fun e => con (row ((slots + 1) * slots) (fun j => if j / slots = e then -1 else 0) 1)) ++
    (List.range slots).flatMap fun t => (pairs (slots + 1)).map fun (a, b) => con (among slots t 1 (fun e => e = a ∨ e = b) (-1))

/-- The guard for the clash of `a < b` in the slot `t`. -/
def clash (slots t a b : Nat) : Src := .row (slots + 1 + t * (slots * (slots + 1) / 2) + b * (b - 1) / 2 + a)

/-- From "at most one of the first `e`" to "at most one of the first `e + 1`" in the slot `t`, where line `at_` comes next: a sum of the old row and the `e` new clashes, then a division by `e`. -/
def widen (slots t at_ e : Nat) : List Line :=
  let before := if e = 2 then clash slots t 0 1 else .line (at_ - 1)
  [⟨.sum (((e : Int) - 1, before) :: (List.range e).map fun a => (1, clash slots t a e)), among slots t e (· ≤ e) (1 - 2 * e)⟩, ⟨.div e (.line at_), among slots t 1 (· ≤ e) (-1)⟩]

/-- `2 · (slots - 1)` lines for each slot, then the sum: every exam has a slot, and each slot has at most one. -/
def placed (slots : Nat) : Derivation :=
  let each := 2 * (slots - 1)
  ⟨((List.range slots).flatMap fun t => (List.range (slots - 1)).flatMap fun i => widen slots t (t * each + 2 * i) (i + 2)) ++
    [⟨.sum (((List.range (slots + 1)).map fun e => (1, .row e)) ++ (List.range slots).map fun t => (1, .line ((t + 1) * each - 1))), row ((slots + 1) * slots) (fun _ => 0) 1⟩], .line (slots * each)⟩

theorem flat_length {α : Type} (c : Nat) (f : Nat → List α) (h : ∀ i, (f i).length = c) : ∀ n, ((List.range n).flatMap f).length = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by rw [List.range_succ, List.flatMap_append, List.length_append, flat_length c f h n, Nat.succ_mul, List.flatMap_singleton, h]

/-- **The number of lines grows with the square of the number of slots.** -/
theorem placed_lines (slots : Nat) : (placed slots).lines.length = slots * ((slots - 1) * 2) + 1 := by
  unfold placed
  rw [List.length_append, flat_length ((slots - 1) * 2) _ fun t => flat_length 2 _ (fun _ => rfl) _]
  rfl

end Cleap.Bridge.M121Long
