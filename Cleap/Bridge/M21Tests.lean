import Cleap.Bridge.M13Sum
import Cleap.Bridge.M15Client
import Cleap.Bridge.M15Sum
import Cleap.Bridge.M21Client
import Cleap.Bridge.M21Point

/-!
# Cleap.Bridge.M21Tests: positive answers for the requests that step M15 left open (step M21)

doc/TASK-LEAN-PARALLEL-478.md M21; doc/reports/REPORT-M21.md. The tables come from `scripts/m21/cases.py`. Numbers are in the order of the rows,
innermost binder first.
-/

open Cleap.Source (Env Tm Val Total Derives)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M21Client
open Cleap.Bridge.M21Point
open Cleap.Bridge.ValRule (libXVChecker)

namespace Cleap.Bridge.M21Tests

/-- The reason of a refusal, or none where the numbers are accepted. -/
def refused {Γ : Cleap.Source.Ctx} {a : Cleap.Source.Ty} (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (y : List Nat) : Option Refusal :=
  match accept ρ e v ⟨y, "a test"⟩ with
  | .ok _ => none
  | .error r => some r

/-! ## The generated requests with a result

Eleven that step M15 recorded, and thirty-seven that it left open. -/

structure Result where
  system : String
  value : Nat
  unknowns : Nat
  guards : Guards
  /-- What the bounded search finds. -/
  numbers : List Nat
  side : Nat
  units : Nat
  /-- What step M15 recorded. -/
  recorded : Option (List Nat)

abbrev Result.term (r : Result) : Tm [] .nat := query r.unknowns r.guards

def results : List Result := [
  ⟨"A:1158", 0, 4, [([-1, -3, 1, 2], 3), ([-3, -2, 1, -2], -2), ([0, 2, -2, 1], -9), ([1, 1, -1, -2], 5), ([-2, 2, -1, -1], 8)], [0, 13,
    32, 2], 63, 700, none⟩,
  ⟨"A:3044", 0, 4, [([2, -1, -1, 2], 4), ([0, -3, -2, 0], -2), ([-1, -3, 0, 0], -1), ([2, 1, 2, -3], 0), ([-1, 0, -2, -1], -4)], [0, 12,
    0, 4], 15, 271, none⟩,
  ⟨"A:3044", 3, 4, [([2, -1, -1, 2], 4), ([0, -3, -2, 0], -2), ([-1, -3, 0, 0], -1), ([2, 1, 2, -3], 0), ([-1, 0, -2, -1], -4)], [3, 42,
    0, 16], 63, 3885, none⟩,
  ⟨"A:4196", 0, 4, [([2, -1, 1, 1], 7), ([0, 1, -3, -1], -2), ([-1, -3, 1, -2], 7), ([-3, -3, -3, 1], 2)], [0, 10, 3, 0], 15, 19, none⟩,
  ⟨"A:4196", 3, 4, [([2, -1, 1, 1], 7), ([0, 1, -3, -1], -2), ([-1, -3, 1, -2], 7), ([-3, -3, -3, 1], 2)], [3, 19, 6, 0], 31, 47, none⟩,
  ⟨"A:4365", 0, 4, [([-3, 2, -3, 2], 7), ([-1, 1, 2, -2], -1), ([2, 0, -1, -2], -2), ([0, -3, -1, -3], -1), ([0, -2, -2, 2], 5)], [0, 5,
    21, 23], 31, 293, none⟩,
  ⟨"A:7126", 0, 4, [([0, 1, 0, -3], 8), ([2, 0, -1, 1], 5), ([-3, -3, 2, -3], 1), ([2, -2, 2, -2], 3)], [0, 7, 10, 5], 15, 120, none⟩,
  ⟨"A:7126", 3, 4, [([0, 1, 0, -3], 8), ([2, 0, -1, 1], 5), ([-3, -3, 2, -3], 1), ([2, -2, 2, -2], 3)], [3, 16, 19, 8], 31, 431, none⟩,
  ⟨"A:7447", 3, 4, [([2, -3, 2, 2], -4), ([-2, -2, -1, 1], 8), ([1, -3, -3, -1], -5), ([1, 2, -3, -1], 3)], [3, 4, 5, 0], 7, 18, none⟩,
  ⟨"A:9777", 0, 4, [([-1, 1, -2, 2], 2), ([2, -3, 2, -1], 1), ([2, -2, 2, -2], 4), ([-2, -1, -1, 0], -4)], [0, 6, 4, 0], 7, 46, none⟩,
  ⟨"A:9777", 3, 4, [([-1, 1, -2, 2], 2), ([2, -3, 2, -1], 1), ([2, -2, 2, -2], 4), ([-2, -1, -1, 0], -4)], [3, 9, 4, 0], 15, 137, none⟩,
  ⟨"A:11524", 0, 4, [([-3, -2, 1, 1], 3), ([1, 1, -3, -1], 8), ([0, -3, 2, -3], 6), ([0, -1, 2, -3], 4), ([0, -1, 2, 2], -7)], [0, 6, 4,
    2], 7, 25, none⟩,
  ⟨"A:11524", 3, 4, [([-3, -2, 1, 1], 3), ([1, 1, -3, -1], 8), ([0, -3, 2, -3], 6), ([0, -1, 2, -3], 4), ([0, -1, 2, 2], -7)], [3, 12,
    7, 2], 15, 130, none⟩,
  ⟨"A:11989", 3, 4, [([0, -1, 0, 1], -1), ([2, -2, -2, -2], -1), ([1, 0, -3, 2], -4), ([-3, 2, 2, -1], 7)], [3, 1, 1, 2], 3, 9, none⟩,
  ⟨"A:13147", 0, 4, [([2, -3, -2, 2], -7), ([-1, 1, 1, -1], 8), ([-1, -2, -3, 2], -5)], [0, 9, 11, 28], 31, 249, none⟩,
  ⟨"A:13147", 3, 4, [([2, -3, -2, 2], -7), ([-1, 1, 1, -1], 8), ([-1, -2, -3, 2], -5)], [3, 9, 2, 16], 31, 310, none⟩,
  ⟨"A:13592", 0, 4, [([-3, -2, -2, -2], 7), ([1, 1, -1, -1], 4), ([-3, -2, 1, 2], 6)], [0, 10, 14, 0], 15, 95, none⟩,
  ⟨"A:13592", 3, 4, [([-3, -2, -2, -2], 7), ([1, 1, -1, -1], 4), ([-3, -2, 1, 2], 6)], [3, 4, 11, 0], 15, 86, none⟩,
  ⟨"A:13863", 3, 4, [([0, 2, -3, -2], 9), ([-2, -2, 2, 1], 5), ([-1, -2, -2, -3], 4), ([-2, 0, 1, -3], 0), ([0, 1, -1, 2], -5)], [3, 7,
    7, 1], 7, 42, some [3, 8, 7, 2]⟩,
  ⟨"A:14355", 3, 4, [([-2, 2, 1, -2], 5), ([2, -1, -3, -1], -3), ([1, -2, 2, -2], 7), ([2, -1, -2, 2], 7), ([-2, -3, 0, 0], 9)], [3, 8,
    21, 18], 31, 371, none⟩,
  ⟨"A:14530", 3, 4, [([2, -2, -2, 0], -3), ([-1, -3, 0, 0], -5), ([2, -3, 1, -1], 2), ([1, -1, -1, 1], 1), ([-1, -3, 0, 1], -3)], [3, 3,
    1, 0], 3, 5, none⟩,
  ⟨"A:16517", 3, 4, [([1, -1, -3, 0], 7), ([-3, 2, -1, -2], -8), ([2, 2, -3, -1], 9), ([1, -3, 2, 2], -8)], [3, 3, 7, 0], 7, 12, none⟩,
  ⟨"A:17001", 0, 4, [([-2, 0, -1, -1], 4), ([2, 1, 2, -1], -2), ([-2, 2, -2, 2], -1)], [0, 0, 2, 2], 3, 5, none⟩,
  ⟨"A:17055", 3, 4, [([2, 1, 2, -1], 2), ([1, -3, -1, 1], -3)], [3, 4, 0, 12], 15, 22, none⟩,
  ⟨"A:17159", 0, 4, [([1, 1, -1, 0], -6), ([-2, 0, -2, 1], -3), ([-1, -1, 1, 2], 5), ([-3, -2, 1, -2], 8), ([1, 1, -3, -3], 1)], [0, 8,
    3, 0], 15, 22, some [0, 8, 3, 0]⟩,
  ⟨"A:17159", 3, 4, [([1, 1, -1, 0], -6), ([-2, 0, -2, 1], -3), ([-1, -1, 1, 2], 5), ([-3, -2, 1, -2], 8), ([1, 1, -3, -3], 1)], [3, 5,
    3, 0], 7, 19, some [3, 5, 3, 0]⟩,
  ⟨"A:17932", 3, 4, [([1, -3, -1, -2], 5), ([1, 0, -2, 1], 6), ([-3, 2, 0, -1], -6), ([1, -2, 2, -1], -6)], [3, 3, 5, 1], 7, 13, none⟩,
  ⟨"A:18330", 3, 4, [([1, -1, -2, -3], 0), ([0, 1, 0, -1], -1), ([0, -2, 1, -2], -4), ([2, 1, -1, 2], 1), ([-1, 0, -1, 2], 4)], [3, 3,
    14, 2], 15, 38, none⟩,
  ⟨"A:19208", 0, 4, [([0, 2, -1, -2], 8), ([2, -3, -1, 2], 3), ([-1, 0, -3, -1], -1), ([2, 1, 1, -3], 7), ([-3, -1, 1, 1], -9)], [0, 3,
    4, 5], 7, 34, some [0, 8, 9, 8]⟩,
  ⟨"A:19208", 3, 4, [([0, 2, -1, -2], 8), ([2, -3, -1, 2], 3), ([-1, 0, -3, -1], -1), ([2, 1, 1, -3], 7), ([-3, -1, 1, 1], -9)], [3, 6,
    11, 10], 15, 121, some [3, 36, 28, 26]⟩,
  ⟨"A:19660", 0, 4, [([2, 1, 2, -2], 9), ([0, -2, -1, 2], 8), ([1, -3, 1, 1], -5)], [0, 17, 0, 13], 31, 443, none⟩,
  ⟨"A:19660", 3, 4, [([2, 1, 2, -2], 9), ([0, -2, -1, 2], 8), ([1, -3, 1, 1], -5)], [3, 23, 0, 19], 31, 435, none⟩,
  ⟨"A:19888", 0, 4, [([1, -1, -1, 0], 6), ([-2, 2, 0, -2], -2), ([-1, -1, -1, -2], -1), ([2, -1, 1, 1], -1)], [0, 4, 2, 3], 7, 13, some
    [0, 4, 2, 3]⟩,
  ⟨"B:3038", 3, 4, [([0, 1, -1, -1], 4), ([1, -1, 1, 0], -8), ([-1, -1, 0, 0], 4), ([-1, 1, -1, 1], 4)], [3, 1, 4, 1], 7, 12, some [3,
    1, 6, 4]⟩,
  ⟨"B:6062", 3, 4, [([-1, 1, 0, 0], -2), ([-1, -1, -1, 0], 9), ([0, 0, -1, 1], -6), ([0, -1, 1, -1], 9)], [3, 4, 2, 7], 7, 6, none⟩,
  ⟨"B:8319", 3, 4, [([0, -1, 0, 0], -3), ([1, 0, -1, 1], 8), ([-1, -1, 1, -1], 6), ([0, -1, 1, -1], 5)], [3, 16, 11, 0], 31, 423, none⟩,
  ⟨"B:15519", 0, 4, [([1, 0, 1, -1], 1), ([-1, 1, -1, -1], 2), ([1, -1, -1, 1], 8)], [0, 9, 5, 6], 15, 145, none⟩,
  ⟨"B:17923", 3, 4, [([0, -1, -1, 0], 9), ([-1, -1, 1, 1], -2), ([0, 1, 0, -1], 5)], [3, 9, 0, 14], 15, 65, some [3, 9, 0, 14]⟩,
  ⟨"C:1810", 0, 4, [([-2, -1, 2, 1], -2), ([1, 2, -2, 0], -91), ([-1, -1, 0, -2], 105)], [0, 34, 0, 36], 63, 378, none⟩,
  ⟨"C:2521", 0, 4, [([-2, -2, 1, -1], 67), ([-1, -2, -2, 0], 45), ([2, 1, -2, -2], 72), ([-2, -2, 1, 2], 13), ([1, 1, -1, 1], 89)], [0,
    156, 245, 0], 255, 1209, none⟩,
  ⟨"C:2521", 3, 4, [([-2, -2, 1, -1], 67), ([-1, -2, -2, 0], 45), ([2, 1, -2, -2], 72), ([-2, -2, 1, 2], 13), ([1, 1, -1, 1], 89)], [3,
    153, 245, 0], 255, 1209, none⟩,
  ⟨"C:2943", 0, 4, [([1, -2, -1, -2], -17), ([-2, -2, -1, 0], 72), ([-1, -2, 2, 0], -76), ([-1, 2, -1, 0], 6), ([-2, -2, 2, -1], -31)],
    [0, 12, 48, 41], 63, 12, none⟩,
  ⟨"C:3594", 0, 4, [([-1, 1, -2, 1], 16), ([2, 0, 2, 0], -41), ([1, 0, -2, 0], 20), ([-1, -2, -2, -1], 86)], [0, 22, 20, 2], 31, 80,
    none⟩,
  ⟨"C:6628", 0, 4, [([2, 2, -1, 1], -81), ([0, 1, -1, -1], -5), ([0, -2, -2, 1], -38), ([0, -1, 0, -1], -90), ([-1, -2, 1, 2], 26)], [0,
    21, 16, 0], 31, 105, some [0, 39, 16, 18]⟩,
  ⟨"C:6628", 3, 4, [([2, 2, -1, 1], -81), ([0, 1, -1, -1], -5), ([0, -2, -2, 1], -38), ([0, -1, 0, -1], -90), ([-1, -2, 1, 2], 26)], [3,
    18, 13, 0], 31, 90, some [3, 35, 13, 17]⟩,
  ⟨"C:8995", 0, 4, [([-1, 1, -1, 1], -34), ([0, -2, -2, 2], 68), ([1, -2, 2, -1], -63)], [0, 3, 31, 0], 31, 4, some [0, 56, 153, 131]⟩,
  ⟨"C:9488", 0, 4, [([-2, 1, -2, -1], 98), ([1, -2, 2, 1], 72), ([0, 0, 0, -2], 64), ([-1, 2, -2, -2], -81)], [0, 170, 7, 254], 255,
    11112, none⟩,
  ⟨"C:9488", 3, 4, [([-2, 1, -2, -1], 98), ([1, -2, 2, 1], 72), ([0, 0, 0, -2], 64), ([-1, 2, -2, -2], -81)], [3, 167, 2, 255], 255,
    10568, none⟩]

/-- The rows of the request are those of the text, the grammar has it, and the numbers found and recorded are accepted **on the term**. -/
def Result.ok (r : Result) : Bool :=
  decide (valueSystem .nil r.term (.ofNat r.value) = (r.unknowns, textRows r.unknowns r.guards r.value)) &&
    Readable .nil r.term (.ofNat r.value) && refused .nil r.term (.ofNat r.value) r.numbers == none &&
    r.recorded.all fun y => refused .nil r.term (.ofNat r.value) y == none

set_option maxRecDepth 4096 in
theorem results_ok : ∀ r ∈ results, r.ok = true := List.all_eq_true.mp (by decide +kernel)

/-- **Each is a result of its query** (M21.2): a derivation, from the check on the term. -/
theorem results_derive : ∀ r ∈ results, Derives .nil r.term (.ofNat r.value) := by
  intro r hr
  have h := results_ok r hr
  unfold Result.ok at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h := h.1.2
  unfold refused at h
  split at h
  · rename_i m _; exact m.reach.derives
  · cases h

/-- **How many**: 48 requests in 35 systems, with 0 and 3 both in 13 of them; 11 were recorded, 4 with the same numbers. -/
theorem results_count :
    let new := results.filter (·.recorded.isNone)
    results.length = 48 ∧ (results.map (·.system)).eraseDups.length = 35 ∧
    (results.map fun r => (r.system, r.value)).Nodup ∧ results.all (fun r => r.value == 0 || r.value == 3) = true ∧
    new.length = 37 ∧ (new.map (·.system)).eraseDups.length = 27 ∧
    (results.filter fun r => r.recorded == some r.numbers).length = 4 := by
  decide +kernel

/-- **The search gives these numbers**, with this side and this work, for the requests that take at most 25 units. The others are repeated outside
the library (`scripts/m21/run.sh`, `replay.sh`). -/
theorem results_sought : ((results.filter (·.units ≤ 25)).all fun r =>
      decide (seek? sides work .nil r.term (.ofNat r.value) = some (.found r.side r.numbers (work - r.units)))) = true ∧
    (results.filter (·.units ≤ 25)).length = 16 := by
  decide +kernel

/-! ## Those that no number satisfies -/

structure Fraction where
  system : String
  value : Nat
  unknowns : Nat
  guards : Guards
  /-- A solution in fractions over a common denominator. -/
  numerators : List Nat
  denominator : Nat

/-- The requests that have a solution in fractions and none in numbers. -/
def fractions : List Fraction := [
  ⟨"A:8533", 0, 3, [([-3, 2, 1], -2), ([-1, -1, -3], 2), ([-3, -1, -3], -5), ([-1, -2, 0], 1)], [0, 1, 1], 2⟩,
  ⟨"A:9648", 0, 4, [([-1, 2, 2, 2], -5), ([-2, -3, -1, -1], 7)], [0, 5, 0, 0], 2⟩,
  ⟨"A:10830", 0, 3, [([0, -1, -3], 2), ([1, -1, -1], -9), ([-2, -2, -2], 7), ([2, 2, 2], -7)], [0, 7, 0], 2⟩,
  ⟨"A:13958", 0, 4, [([-1, 0, 2, 1], -3), ([1, 2, -3, -2], 4), ([1, -3, -1, -2], -5), ([-1, 1, 2, -3], 4), ([-3, -3, -2, 1], 1)], [0, 3,
    2, 8], 4⟩,
  ⟨"A:15036", 3, 4, [([-1, 2, -3, 1], 7), ([-3, 1, 2, -3], 0), ([-2, -1, 2, -1], 0), ([-2, -2, 2, 0], 5)], [6, 5, 6, 0], 2⟩,
  ⟨"A:17996", 0, 4, [([0, 1, -1, -1], -6), ([-2, 0, 2, -1], -1), ([-1, -3, -1, 1], 7), ([-3, 0, 0, -3], 7), ([-1, 1, 0, 1], -5)], [0, 8,
    4, 7], 3⟩,
  ⟨"A:18624", 0, 4, [([0, 0, -2, 2], -3), ([1, 2, 2, -3], 7), ([-2, -2, 1, -1], -8), ([0, -2, 2, -1], -1), ([1, 2, 2, -3], 4)], [0, 0,
    5, 8], 2⟩,
  ⟨"C:4679", 3, 4, [([-2, -1, -1, -1], 114), ([0, 1, 0, 2], -53), ([2, 1, 2, -2], -116), ([-2, -1, 0, 0], -86)], [6, 0, 163, 53], 2⟩]


def Fraction.ok (f : Fraction) : Bool :=
  decide (valueSystem .nil (query f.unknowns f.guards) (.ofNat f.value) = (f.unknowns, textRows f.unknowns f.guards f.value)) &&
    decide (0 < f.denominator) && f.numerators.length == f.unknowns &&
    (textRows f.unknowns f.guards f.value).all fun c => decide (dot c.cs f.numerators + f.denominator * c.k ≤ 0)

theorem fractions_ok : ∀ f ∈ fractions, f.ok = true := List.all_eq_true.mp (by decide +kernel)

/-- **No sum excludes them**, whatever the multipliers: fractions satisfy the rows. -/
theorem fractions_no_sum : ∀ f ∈ fractions, ∀ ls : List Int,
    Cleap.Bridge.M15Sum.valueSumOk .nil (query f.unknowns f.guards) (.ofNat f.value) ls = false := by
  intro f hf ls
  have h := fractions_ok f hf
  unfold Fraction.ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold Cleap.Bridge.M15Sum.valueSumOk
  rw [h1]
  dsimp only
  rw [Cleap.Bridge.M13Sum.no_sum_of_fraction (y := f.numerators) (d := f.denominator) (by omega)
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp h4 c hc)) h3 ls, Bool.and_false]

/-- Rows without a solution exclude the value. -/
theorem excluded {n : Nat} {s : Guards} {v : Nat} (h : valueSystem .nil (query n s) (.ofNat v) = (n, textRows n s v))
    (hn : ∀ y : List Nat, y.length = n → ¬ Sol (textRows n s v) y) : ¬ Derives .nil (query n s) (.ofNat v) := fun hd => by
  obtain ⟨y, hl, hy⟩ := valueSystem_sol (Total.ofNat v) hd
  rw [h] at hl hy
  exact hn y hl hy

theorem sol_cons {c : Con} {gs : List Con} {y : List Nat} : Sol (c :: gs) y ↔ dot c.cs y + c.k ≤ 0 ∧ Sol gs y := by
  unfold Sol
  rw [List.forall_mem_cons]
  exact and_congr_left' (by unfold Con.holds; exact decide_eq_true_iff)

/-- **A proof for each example** (M21.3): no numbers satisfy its rows, so its value isn't a result. This is linear arithmetic on these eight, and
not a rule. -/
theorem fractions_excluded : ∀ f ∈ fractions, ¬ Derives .nil (query f.unknowns f.guards) (.ofNat f.value) := by
  intro f hf
  have h := fractions_ok f hf
  unfold Fraction.ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine excluded h.1.1.1 ?_
  simp only [fractions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro y hl hy
    dsimp only [textRows, List.range, List.range.loop, List.map, List.zipIdx, List.append] at hl hy
    match y, hl with
    | [a, b, c], _ | [a, b, c, d], _ =>
      simp only [List.cons_append, List.nil_append, KicsLean.GTerm.nat_beq_self, Nat.reduceBEq, Nat.reduceAdd,
        Bool.false_eq_true, ite_true, ite_false, sol_cons, dot] at hy
      omega

/-! ## The three that a sum excludes -/

/-- `scripts/m15/supplied.tsv`: the multipliers that step M15 has from outside the library. -/
def summed : List (String × Nat × Nat × Guards × List Int) := [
  ("A:12374", 0, 4, [([2, -1, -1, -3], -9), ([-2, -3, 1, 2], 2), ([0, 2, -2, -3], -9), ([1, 2, 1, 1], -3), ([-2, -2, 1, -1], 6)],
    [0, 0, 0, 1, 1, 1, 0]),
  ("A:18771", 0, 4, [([-3, 0, -3, -3], -6), ([-3, 1, -2, -3], -8), ([2, 2, -1, 0], -5), ([1, -1, 2, 2], 1), ([-3, -1, 0, -1], 4)],
    [0, 0, 3, 2, 4, 4, 0]),
  ("A:18771", 3, 4, [([-3, 0, -3, -3], -6), ([-3, 1, -2, -3], -8), ([2, 2, -1, 0], -5), ([1, -1, 2, 2], 1), ([-3, -1, 0, -1], 4)],
    [0, 0, 1, 1, 0, 0, 2])]

theorem summed_ok : ∀ s ∈ summed, Cleap.Bridge.M15Sum.valueSumOk .nil (query s.2.2.1 s.2.2.2.1) (.ofNat s.2.1) s.2.2.2.2 = true :=
  List.all_eq_true.mp (show (summed.all fun s =>
    Cleap.Bridge.M15Sum.valueSumOk .nil (query s.2.2.1 s.2.2.2.1) (.ofNat s.2.1) s.2.2.2.2) = true by decide +kernel)

theorem summed_excluded : ∀ s ∈ summed, ¬ Derives .nil (query s.2.2.1 s.2.2.2.1) (.ofNat s.2.1) :=
  fun s hs => Cleap.Bridge.M15Sum.valueSumOk_excl (summed_ok s hs) (Total.ofNat _)

/-- **No request is in two of the tables**, and with the eleven of step M15 there are 59. -/
theorem all_apart :
    let ids := results.map (fun r => (r.system, r.value)) ++ fractions.map (fun f => (f.system, f.value)) ++
      summed.map fun s => (s.1, s.2.1)
    ids.length = 59 ∧ ids.Nodup := by decide +kernel

/-! ## Controls (M21.3) -/

/-- `a ≤ 2` and `3 ≤ a`. -/
def contradictory : Tm [] .nat := query 1 [([1], -2), ([-1], 3)]

/-- **A contradictory system**: every box is gone through, and no numbers are accepted. The exclusion is the sum's, not the search's. -/
theorem contradictory_none :
    seek? sides work .nil contradictory (.ofNat 3) = some (.missed (some 255) work) ∧
    (List.range 6).map (fun x => refused .nil contradictory (.ofNat 3) [x]) =
      [some (.guard 2), some (.guard 2), some (.guard 2), some (.guard 1), some (.guard 1), some (.guard 1)] ∧
    Cleap.Bridge.M15Sum.valueSumOk .nil contradictory (.ofNat 3) [1, 1, 0, 0] = true := by decide +kernel

/-- `A:17159`, which gives 0 and 3. -/
def two : Tm [] .nat :=
  query 4 [([1, 1, -1, 0], -6), ([-2, 0, -2, 1], -3), ([-1, -1, 1, 2], 5), ([-3, -2, 1, -2], 8), ([1, 1, -3, -3], 1)]

/-- **Both values, each with its own numbers.** At the other value the same numbers satisfy every guard and are refused for the result. -/
theorem two_both :
    refused .nil two (.ofNat 0) [0, 8, 3, 0] = none ∧ refused .nil two (.ofNat 3) [3, 5, 3, 0] = none ∧
    refused .nil two (.ofNat 3) [0, 8, 3, 0] = some (.result (some 0)) ∧
    refused .nil two (.ofNat 0) [3, 5, 3, 0] = some (.result (some 3)) := by decide +kernel

/-- **One more or one less** (the last number is 0, so only one more), and a list of another length, or in the other order. -/
theorem off_by_one :
    [[4, 5, 3, 0], [2, 5, 3, 0], [3, 6, 3, 0], [3, 4, 3, 0], [3, 5, 4, 0], [3, 5, 2, 0], [3, 5, 3, 1]].map
      (refused .nil two (.ofNat 3)) =
      [some (.guard 5), some (.guard 3), some (.guard 5), some (.guard 3), some (.guard 3), some (.guard 5), some (.guard 3)] ∧
    [[], [3, 5, 3], [3, 5, 3, 0, 0], [0, 3, 5, 3]].map (refused .nil two (.ofNat 3)) =
      [some (.length 4 0), some (.length 4 3), some (.length 4 5), some (.guard 3)] := by decide +kernel

/-- `A:16517` at 3 has a result with the largest number 7. -/
def beyond : Tm [] .nat := query 4 [([1, -1, -3, 0], 7), ([-3, 2, -1, -2], -8), ([2, 2, -3, -1], 9), ([1, -3, 2, 2], -8)]

/-- **A miss is about its box, and running out is about nothing**: the same request, with fewer boxes, with less work, and with enough. -/
theorem beyond_box :
    seek? [0, 1, 3] work .nil beyond (.ofNat 3) = some (.missed (some 3) work) ∧
    seek? sides 6 .nil beyond (.ofNat 3) = some (.spent (some 3) 7) ∧
    seek? sides work .nil beyond (.ofNat 3) = some (.found 7 [3, 3, 7, 0] 99988) := by decide +kernel

/-! ### The environment -/

abbrev at' (p q : Nat) : Env [.nat, .nat] := Inp.env (priced.input p q)

/-- **Swapping the two public values matters**: the numbers for `p = 2` and `q = 3` fail a guard for `p = 3` and `q = 2`, which
has others. The two values are in the rows. -/
theorem priced_swapped :
    refused (at' 2 3) priced.negQuery.body (.ofNat 3) [3, 4, 0, 12] = none ∧
    refused (at' 3 2) priced.negQuery.body (.ofNat 3) [3, 4, 0, 12] = some (.guard 1) ∧
    refused (at' 3 2) priced.negQuery.body (.ofNat 3) [3, 5, 0, 14] = none ∧
    ((valueSystem (at' 2 3) priced.negQuery.body (.ofNat 3)).2.map (·.k), (valueSystem (at' 3 2) priced.negQuery.body (.ofNat 3)).2.map (·.k)) =
      ([2, -3, -3, 3], [3, -2, -3, 3]) := by decide +kernel

/-! ## Outside the grammar (M21.1)

Numbers satisfy the rows, and the term doesn't give the value. -/

/-- `a ≤ 0`, `b ≤ 0`, and `a + b` for the result: two private numbers, so the request has no row for its value. -/
def twoSum : Tm [] .nat :=
  .let_ .free (.let_ .free (.guard (.atom .le [(1, .there .here)] 0) (.guard (.atom .le [(1, .here)] 0)
    (.recNat (.var (.there .here)) (.var .here) (.succ (.var .here))))))

/-- **The rows leave the result out**: zeros satisfy both, the guards hold, and the term gives 0 and not 3. -/
theorem twoSum_gap :
    (valueSystem .nil twoSum (.ofNat 3)).2.all (Con.holds · [0, 0]) = true ∧ (valueSystem .nil twoSum (.ofNat 3)).1 = 2 ∧
    Readable .nil twoSum (.ofNat 3) = false ∧ seek? sides work .nil twoSum (.ofNat 3) = none ∧
    refused .nil twoSum (.ofNat 3) [0, 0] = some (.result (some 0)) ∧ refused .nil twoSum (.ofNat 0) [0, 0] = none := by decide +kernel

theorem twoSum_excluded : ¬ Derives .nil twoSum (.ofNat 3) := fun hd => by
  obtain ⟨y, m, hl, hs, -, hm, he⟩ := equation_sol (Under.zero _) (Total.ofNat 3) hd (cs := [1, 1]) (k := 0) (by decide +kernel)
  have hm : some 3 = some m := hm
  cases hm
  match y, hl with
  | [a, b], _ =>
    have hs : Sol [⟨1, [0, 1], 0⟩, ⟨2, [1, 0], 0⟩] [a, b] := hs
    simp only [sol_cons, dot] at hs he
    omega

/-- `let a := free; a ≤ p &> a`, where the public `p` has no value. -/
def noPublic : Tm [.nat] .nat := .let_ .free (.guard (.atom .le [(1, .here), (-1, .there .here)] 0) (.var .here))

/-- **The rows read a missing public value as 0**: zero satisfies them, and no value is a result. -/
theorem noPublic_gap :
    (valueSystem (.cons .bot .nil) noPublic (.ofNat 0)).2.all (Con.holds · [0]) = true ∧
    Readable (.cons .bot .nil) noPublic (.ofNat 0) = false ∧
    refused (.cons .bot .nil) noPublic (.ofNat 0) [0] = some (.guard 1) ∧
    Readable (.cons (.ofNat 0) .nil) noPublic (.ofNat 0) = true := by decide +kernel

theorem noPublic_excluded : ¬ Derives (.cons .bot .nil) noPublic (.ofNat 0) := fun hd => by
  obtain ⟨u, -, hd⟩ := Derives.let_iff.mp hd
  have h := Cleap.Bridge.AbsRules.leadAtoms_holds (Total.ofNat 0) hd _ (.head _)
  obtain ⟨s, hs, -⟩ := Derives.atom_one_iff.mp h
  simp [Cleap.Source.linVal, Env.get, Val.num?] at hs

/-! ## Beside the replies (M21.4) -/

/--
info: unanswered: no certificate found (the checker returned nothing; its knowledge of the table is not supplied)
searches of the table not exact at this input: valueClash (checker: libXVChecker); not finding a certificate does not mean the input has a result
cuts of the round, beside the outcome: none
-/
#guard_msgs in
#logic_neg_show priced.reply (Request.value (priced.input 2 3) (.ofNat 3)) run

/-- The suggestion for `priced`. -/
def hint : Suggestion := ⟨[3, 4, 0, 12], "scripts/m21"⟩

/-- **The suggestion answers its own request, and no other**: not the swapped input, and not another value. -/
theorem hint_points :
    let answer := fun p q v => (firstPoint? (at' p q) priced.negQuery.body (.ofNat v) [hint]).map (·.unknowns)
    answer 2 3 3 = some [12, 0, 4, 3] ∧ answer 3 2 3 = none ∧ answer 2 3 0 = none := by decide +kernel

/-- What the reply would be with suggestions behind the library's finder. -/
def withPoints {Γ : Cleap.Source.Ctx} (tbl : Table Cleap.Bridge.ValRule.libXV.Root) (body : Tm Γ .nat) (ps : List Suggestion)
    (input : Inp Γ) (v : Nat) :
    Status Cleap.Bridge.ValRule.libXV.Cert Cleap.Bridge.ValRule.libXV.Root :=
  statusAt libXVChecker tbl (Inp.env input) body (.ofNat v) false false
    ((orPoints (Cleap.Bridge.LineMember.source body) ps input (.ofNat v)).map (·.unknowns))

open Cleap.Bridge.M15Client in
/-- **A certificate stays**, whatever is suggested: `pinnedCap` excludes 5 by its first guard, and 0 is a result. -/
theorem certificate_stays :
    let r := withPoints pinnedCap.negTable pinnedCap.negQuery.body
    let ps : List Suggestion := [⟨[5, 0, 0, 5], "wrong"⟩, ⟨[0, 0, 0, 0], "for 0"⟩]
    (r ps pinnedCap.input 5 matches .certified ..) = true ∧ r ps pinnedCap.input 5 = r [] pinnedCap.input 5 ∧
    (r ps pinnedCap.input 0 matches .hasResult 0 _) = true := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M21Point.reachOk_of_rows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms reachOk_of_rows
/--
info: 'Cleap.Bridge.M21Point.derives_iff_rows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms derives_iff_rows
/--
info: 'Cleap.Bridge.M21Point.box_says' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms box_says
/--
info: 'Cleap.Bridge.M21Point.sweep_says' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms sweep_says
/--
info: 'Cleap.Bridge.M21Point.seek?_accept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms seek?_accept
/--
info: 'Cleap.Bridge.M21Point.seek?_missed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms seek?_missed
/--
info: 'Cleap.Bridge.M21Point.orPoints_certified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms orPoints_certified
/--
info: 'Cleap.Bridge.M21Tests.results_derive' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms results_derive
/--
info: 'Cleap.Bridge.M21Tests.fractions_excluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms fractions_excluded
/--
info: 'Cleap.Bridge.M21Tests.summed_excluded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms summed_excluded

end Cleap.Bridge.M21Tests
