import Cleap.Bridge.M23Round
import Cleap.Bridge.M25Box
import Cleap.Bridge.M26Tests

/-!
# Cleap.Bridge.M26Boxes: the requests of set E that step M25's finite box excludes (step M26)

doc/TASK-LEAN-AFTER-526.md M26; doc/reports/REPORT-M26.md, section 5a. After the steps M17, M23 and M24, 26 requests had neither a checked
result nor an exclusion. The two tables have all of them, with the certificates of `scripts/m26/boxes.tsv`: `boxes` those that a box excludes,
and `unbounded` those that have no box, each with a derivation in the form of step M23. `boxes.py --check` compares the tables with that file.
-/

open Cleap.Source (Tm Ty)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client
open Cleap.Bridge.M23Round (Derivation checkGuards)
open Cleap.Bridge.M25Box hiding Row

namespace Cleap.Bridge.M26Boxes

/-- The rows of the guards, from their text. -/
def rowsOfText (s : Guards) : List Con := s.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩

/-! ## Excluded by a box -/

structure Boxed where
  /-- The place in set E of step M17. -/
  index : Nat
  unknowns : Nat
  guards : Guards
  /-- For each unknown, how often each guard is taken in the sum that bounds it. -/
  multipliers : List (List Int)
  /-- What the sums give: a side for each unknown, or `none` where one of them is below zero, so that nothing is left to search. -/
  sides : Option (List Nat)

def boxes : List Boxed := [
  ⟨583, 5, [([-2, 0, 0, -1, -1], -2), ([-2, 2, -1, 0, -1], 3), ([0, -2, -2, 1, -1], 3), ([2, -1, 0, -2, 2], -3), ([-2, 1, 2, 0, 0], -3),
    ([2, 1, -2, 1, -1], 3), ([2, 0, -2, 1, 2], 1)], [[0, 0, 0, 1, 2, 2, 0], [0, 0, 0, 0, 3, 2, 1], [0, 0, 0, 1, 3, 2, 0], [0, 0, 0, 0,
    3, 2, 1], [0, 0, 0, 0, 1, 0, 1]], some [1, 0, 3, 0, 1]⟩,
  ⟨923, 5, [([1, 1, 2, -1, 1], -2), ([-2, -2, 2, -2, 0], -1), ([-2, 0, -2, 1, -1], 1), ([1, -1, 0, 2, 1], 1)], [[1, 0, 0, 1], [5, 0, 3,
    1], [1, 0, 0, 1], [1, 0, 1, 1], [1, 0, 1, 1]], some [0, 1, 0, 0, 0]⟩,
  ⟨926, 5, [([-2, 0, -1, 2, -1], -3), ([1, -1, 1, 2, 2], -3), ([-1, -1, 0, -1, 2], -2), ([2, 2, 2, 1, -2], 1), ([1, -2, 1, 1, -2], 1),
    ([-1, 1, 1, 1, 2], -2), ([-2, -1, 0, 1, -2], 3)], [[0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 3, 0, 4, 1], [0, 0, 0, 3, 0, 4, 1], [0, 9, 0, 6,
    0, 5, 8], [0, 1, 0, 0, 0, 1, 0]], some [0, 0, 0, 0, 1]⟩,
  ⟨1528, 5, [([-2, 1, -2, 0, -2], 1), ([1, 0, -2, 2, 2], -3), ([2, -1, 1, 1, -2], -1), ([2, -1, 2, -2, 0], 0), ([-1, 1, 2, -2, -1], 2),
    ([2, 2, 2, 2, -2], -3), ([0, -2, 2, -2, 2], 0)], [[0, 1, 0, 2, 0, 1, 0], [1, 8, 0, 0, 10, 2, 0], [0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0,
    0, 1, 0], [0, 3, 0, 0, 2, 0, 1]], some [0, 0, 0, 1, 0]⟩,
  ⟨1792, 5, [([-1, 0, -2, -1, -2], 1), ([1, -2, 0, 1, -1], -1), ([0, -1, 2, 1, -2], -3), ([-2, 1, 2, 2, 2], -1), ([2, 2, 2, 2, -1], 0),
    ([-2, -1, -1, 0, -2], -3)], [[0, 0, 0, 1, 2, 0], [2, 0, 0, 5, 6, 0], [2, 0, 0, 5, 6, 0], [2, 0, 0, 5, 6, 0], [0, 0, 0, 1, 1, 0]],
    some [0, 0, 0, 0, 1]⟩,
  ⟨2073, 5, [([0, 2, -2, 1, 2], -3), ([-1, -2, 0, 2, 2], 1), ([2, 0, 1, 2, 1], -2), ([-2, -2, -2, 2, 2], -1), ([-1, 2, -1, -2, -1], 1),
    ([0, -1, -2, 2, -2], 1)], [[0, 0, 5, 0, 1, 2], [0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0], [0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 0]], some
    [0, 0, 2, 0, 0]⟩,
  ⟨2228, 4, [([2, 2, 2, 1], -3), ([-1, -1, -2, -1], 3), ([0, -1, -2, 2], 3), ([-2, 2, -2, 1], -2), ([-2, 0, -2, 1], -3)], [[1, 1, 0, 0,
    0], [1, 1, 0, 0, 0], [1, 0, 0, 0, 0], [1, 0, 1, 0, 0]], some [0, 0, 1, 0]⟩,
  ⟨3740, 5, [([2, 2, -1, -1, 0], 3), ([-2, -1, 0, 1, -2], 3), ([-1, -2, 2, 0, 0], 1), ([2, -1, 1, -2, 0], 1), ([1, 2, 1, -2, 2], -1),
    ([-1, 0, -1, 2, -1], 0), ([-2, -1, 0, 1, 2], -1)], [[10, 0, 9, 0, 0, 4, 2], [10, 0, 8, 0, 0, 6, 3], [7, 0, 6, 0, 0, 4, 2], [7, 0, 6,
    0, 0, 4, 2], [4, 0, 3, 0, 0, 1, 2]], none⟩,
  ⟨4048, 5, [([-2, 1, 2, -1, 1], -3), ([-1, -2, 1, 2, 1], -1), ([2, 1, -1, -2, -1], -1), ([-1, -1, -1, 2, 2], -2), ([2, -1, 1, 1, -2],
    -3), ([-1, 0, 2, 1, 2], 0), ([0, 1, 0, 2, -1], 2)], [[0, 0, 5, 0, 0, 4, 3], [0, 0, 1, 0, 0, 2, 3], [0, 0, 1, 0, 0, 2, 3], [0, 0, 1,
    0, 0, 2, 3], [0, 0, 1, 0, 0, 2, 0]], none⟩,
  ⟨4679, 3, [([-1, -1, 2], -1), ([1, 2, -2], 1), ([0, 2, 0], -1), ([2, 1, -2], 1), ([0, 0, -1], -2)], [[1, 0, 0, 1, 0], [1, 1, 0, 0, 0],
    [3, 1, 0, 1, 0]], some [0, 0, 0]⟩,
  ⟨4960, 4, [([-2, 1, -1, -1], 1), ([-2, 1, -1, 0], 1), ([2, 2, 1, 1], -1), ([0, -2, 1, 1], 0)], [[0, 0, 1, 1], [1, 0, 1, 0], [2, 0, 2,
    3], [2, 0, 2, 3]], some [0, 0, 0, 0]⟩,
  ⟨5231, 3, [([-2, 2, 1], -2), ([0, 0, 0], -2), ([-2, 1, -1], 2), ([0, -1, 2], 1), ([0, 0, 1], -1), ([2, -1, -2], 0), ([0, -2, 1], -3)],
    [[4, 0, 0, 3, 0, 5, 0], [2, 0, 0, 1, 0, 2, 0], [0, 0, 0, 0, 1, 0, 0]], some [2, 3, 1]⟩,
  ⟨5695, 4, [([1, 1, -2, 1], -1), ([0, -1, -1, 1], 2), ([0, 0, 0, 1], -3), ([2, -2, -1, 2], 2), ([0, 1, -2, -2], -1), ([-2, 2, 2, -1],
    -3)], [[2, 0, 0, 6, 0, 5], [2, 0, 0, 2, 0, 3], [0, 0, 0, 1, 0, 1], [2, 4, 0, 6, 0, 7]], some [1, 1, 1, 0]⟩,
  ⟨5972, 4, [([-2, -1, -1, 1], 2), ([1, -2, 1, -1], 3), ([1, 0, 1, -2], 1), ([-2, 1, 2, 1], -3), ([-2, -2, -2, 1], 1), ([-1, -2, -1, 1],
    -1), ([2, 0, -1, 2], -3)], [[0, 0, 1, 0, 0, 0, 1], [0, 0, 2, 2, 0, 0, 1], [0, 6, 8, 12, 0, 0, 5], [7, 2, 0, 11, 0, 0, 17]], some [0,
    3, 0, 1]⟩,
  ⟨6472, 3, [([0, 0, 1], 0), ([2, 1, -2], -2), ([2, -2, 2], -1), ([0, -2, 0], 0), ([1, 2, 0], -3), ([-2, -2, -1], 3)], [[5, 2, 0, 0, 0,
    1], [1, 0, 0, 0, 2, 1], [1, 0, 0, 0, 0, 0]], some [0, 1, 0]⟩,
  ⟨6789, 5, [([-1, 2, 0, 2, 2], -3), ([-1, 1, -2, 2, -1], -2), ([0, -2, -2, -2, 1], -1), ([1, 0, 1, 0, 1], 0), ([2, -1, 2, -2, -2], 2),
    ([-2, 2, 1, 2, 1], -1), ([-1, 1, 1, 0, 2], -3)], [[0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 2,
    3, 4, 0], [0, 0, 0, 1, 0, 0, 0]], none⟩,
  ⟨6841, 5, [([2, 2, 2, 1, 1], -3), ([2, -1, 1, -1, 2], 1), ([-1, 1, -1, -2, 2], -3), ([0, 2, 2, -1, -1], -3), ([-1, -2, 1, 1, -1], 1),
    ([-1, 2, 1, 2, 0], -2), ([-1, 1, 1, -2, 0], 2)], [[0, 2, 0, 0, 0, 1, 0], [1, 0, 0, 0, 1, 0, 1], [0, 5, 0, 0, 3, 4, 3], [5, 1, 0, 0,
    7, 0, 5], [12, 3, 0, 0, 17, 0, 13]], none⟩,
  ⟨7081, 4, [([-2, -2, -2, 2], 0), ([-2, 0, -1, 1], -3), ([-2, -1, 2, 2], -3), ([-1, -2, -1, 2], 0), ([2, 1, -2, -1], 3), ([-1, 1, 0,
    -2], 2), ([2, 1, -1, 1], -1)], [[0, 0, 1, 0, 0, 0, 2], [0, 0, 1, 0, 0, 2, 2], [0, 0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 1, 0, 0]], some
    [2, 0, 4, 0]⟩,
  ⟨9137, 5, [([2, 2, 1, 1, -2], -3), ([1, 2, 2, 1, -2], 2), ([1, 2, -1, -2, 1], 2), ([0, -1, -2, 1, 1], -3), ([2, 0, 2, -2, 1], 3),
    ([-1, -2, 2, -1, -1], -1), ([1, 1, 2, -2, -2], -2)], [[0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 1, 1, 0, 0], [0, 2, 0,
    3, 1, 0, 0], [0, 2, 0, 4, 3, 0, 0]], none⟩,
  ⟨9389, 5, [([2, -1, -2, -1, 2], 0), ([-2, 2, 0, -1, 2], -1), ([0, 0, 0, -1, 2], -3), ([1, 0, 2, 1, 0], -2), ([1, 0, 2, 2, 0], -3),
    ([-2, -1, -1, 2, -2], 1), ([-2, 1, 1, 2, 0], 0)], [[8, 3, 0, 7, 0, 0, 2], [11, 9, 0, 8, 0, 0, 6], [0, 0, 0, 2, 0, 0, 1], [8, 0, 0,
    4, 0, 1, 9], [5, 0, 0, 2, 0, 0, 6]], some [1, 1, 0, 0, 0]⟩,
  ⟨9586, 5, [([-1, 1, 0, -1, -2], -3), ([-2, -2, 0, 1, -2], 3), ([1, 1, -2, -2, -1], 3), ([1, 2, -1, 1, 2], 0), ([-1, -2, 0, 2, 2], 3),
    ([0, -2, 2, -2, 1], -3)], [[0, 0, 0, 2, 1, 1], [0, 0, 0, 2, 0, 1], [0, 1, 0, 3, 0, 2], [0, 1, 0, 2, 0, 1], [0, 1, 0, 2, 0, 1]], some
    [0, 1, 3, 0, 0]⟩,
  ⟨9782, 4, [([0, 1, 1, 2], -1), ([-2, 0, 1, -1], 0), ([2, 0, -1, -2], 0), ([0, 2, -1, 1], -1), ([0, -1, -2, -1], 1), ([-1, -1, 0, 0],
    0), ([-2, -1, -2, 1], -2)], [[1, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [3, 2, 2, 0, 0, 0, 0], [2, 0, 0, 0, 1, 0, 0]], some [0,
    0, 1, 0]⟩]

def Boxed.term (b : Boxed) : Tm [] .nat := query b.unknowns b.guards

/-- The verdict of step M25's check on the rows of the term. -/
def Boxed.verdict (b : Boxed) : Verdict :=
  judge true (system (numIx .nil) 0 b.term).1 (system (numIx .nil) 0 b.term).2 b.multipliers 100

/-- The rows are those of the text, and the verdict is an exclusion with the sides of the table. -/
def Boxed.ok (b : Boxed) : Bool :=
  decide (system (numIx .nil) 0 b.term = (b.unknowns, rowsOfText b.guards)) && b.verdict.excludes &&
    match b.verdict with
    | .empty => b.sides.isNone
    | .cleared us => b.sides == some us
    | _ => false

set_option maxRecDepth 4096 in
theorem boxes_ok : ∀ b ∈ boxes, b.ok = true := List.all_eq_true.mp (by decide +kernel)

/-- **None of them has a result**, whatever value is asked for. -/
theorem boxes_excl : ∀ b ∈ boxes, Excl .nil b.term := by
  intro b hb
  have h := boxes_ok b hb
  unfold Boxed.ok at h
  exact guards_excl (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- **How many**, with no request twice. For five the sums alone are a contradiction, and the others need the search. -/
theorem boxes_count : boxes.length = 22 ∧ (boxes.map (·.index)).Nodup ∧
    (boxes.filter (·.sides.isNone)).map (·.index) = [3740, 4048, 6789, 6841, 9137] := by decide +kernel

/-! ## Without a box -/

structure Unboxed where
  index : Nat
  unknowns : Nat
  guards : Guards
  /-- The unknown that has no bound. -/
  unknown : Nat
  denominator : Int
  /-- With the denominator, a solution of the guards in fractions. -/
  fraction : List Nat
  /-- Any multiple of it can be added to that solution. -/
  direction : List Nat
  /-- From the guards to a contradiction, by sums and by integer rounding (step M23). -/
  derivation : Derivation

def unbounded : List Unboxed := [
  ⟨638, 5, [([-1, 2, 1, 0, 2], 0), ([-2, -1, 2, 1, 0], 1), ([-2, -1, 0, 1, 2], -3), ([2, -2, -2, 0, -1], -2), ([1, 2, -1, 1, -2], 0)],
    0, 3, [4, 0, 0, 0, 2], [1, 0, 1, 0, 0], ⟨[⟨.sum [(2, .row 0), (1, .row 3), (2, .unknown 1)], ([0, 0, 0, 0, 3], -2)⟩, ⟨.div 3 (.line
    0), ([0, 0, 0, 0, 1], 0)⟩, ⟨.sum [(1, .row 1), (2, .row 4), (4, .line 1)], ([0, 3, 0, 3, 0], 1)⟩], .line 2⟩⟩,
  ⟨669, 3, [([0, 0, -1], 2), ([2, -1, 0], -3), ([1, -2, 2], -3), ([1, 2, -2], 3), ([-2, -2, 1], 0)], 1, 2, [0, 3, 6], [0, 1, 1], ⟨[⟨.sum
    [(1, .row 2), (1, .unknown 0)], ([0, -2, 2], -3)⟩, ⟨.div 2 (.line 0), ([0, -1, 1], -1)⟩, ⟨.sum [(1, .row 3), (1, .unknown 0)], ([0,
    2, -2], 3)⟩, ⟨.div 2 (.line 2), ([0, 1, -1], 2)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0, 0], 1)⟩], .line 4⟩⟩,
  ⟨5702, 4, [([0, -2, -1, -1], -3), ([-2, 0, -1, -2], 1), ([-1, 1, 1, -1], 3), ([-2, -2, 2, 1], 2), ([0, 1, 2, -1], -3), ([0, 1, -2, 2],
    3)], 0, 2, [9, 0, 3, 0], [1, 0, 0, 0], ⟨[⟨.sum [(2, .row 4), (1, .row 5), (3, .unknown 1)], ([0, 0, 2, 0], -3)⟩, ⟨.div 2 (.line 0),
    ([0, 0, 1, 0], -1)⟩, ⟨.sum [(1, .row 5), (2, .line 1)], ([0, 1, 0, 2], 1)⟩], .line 2⟩⟩,
  ⟨8807, 4, [([0, -1, -1, 2], 1), ([-1, -1, 0, -2], -3), ([-2, 1, 2, 1], 3), ([2, 0, -2, 1], -3)], 0, 2, [5, 0, 2, 0], [1, 0, 1, 0],
    ⟨[⟨.sum [(1, .row 2), (1, .unknown 1), (1, .unknown 3)], ([-2, 0, 2, 0], 3)⟩, ⟨.div 2 (.line 0), ([-1, 0, 1, 0], 2)⟩, ⟨.sum [(1,
    .row 3), (1, .unknown 3)], ([2, 0, -2, 0], -3)⟩, ⟨.div 2 (.line 2), ([1, 0, -1, 0], -1)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0,
    0, 0, 0], 1)⟩], .line 4⟩⟩]

def Unboxed.term (u : Unboxed) : Tm [] .nat := query u.unknowns u.guards

def Unboxed.ok (u : Unboxed) : Bool :=
  decide (system (numIx .nil) 0 u.term = (u.unknowns, rowsOfText u.guards)) &&
    decide (0 < u.denominator ∧ u.fraction.length = u.unknowns ∧ 0 < at0 u.direction u.unknown ∧ u.unknown < u.unknowns) &&
    (rowsOfText u.guards).all fun c => decide (dot c.cs u.fraction + u.denominator * c.k ≤ 0 ∧ dot c.cs u.direction ≤ 0)

theorem unbounded_ok : ∀ u ∈ unbounded, u.ok = true := List.all_eq_true.mp (by decide +kernel)

/-- **No box can exclude the other four**: every certificate is refused, with any amount of work. -/
theorem unbounded_refused : ∀ u ∈ unbounded, ∀ (lss : List (List Int)) (work : Nat),
    ∃ why, judge true (system (numIx .nil) 0 u.term).1 (system (numIx .nil) 0 u.term).2 lss work = .refused why := by
  intro u hu lss work
  have h := unbounded_ok u hu
  unfold Unboxed.ok at h
  have ⟨h, hr⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hd, hl, hi, hn⟩ := of_decide_eq_true hd
  have hr := fun c hc => of_decide_eq_true (List.all_eq_true.mp hr c hc)
  rw [of_decide_eq_true hs]
  exact unbounded_blocks hd hl (fun c hc => (hr c hc).1) (fun c hc => (hr c hc).2) hi hn lss work

/-- Which they are, and that the two tables have no request in common with each other or with the results. -/
theorem unbounded_count : unbounded.map (·.index) = [638, 669, 5702, 8807] ∧
    (boxes.map (·.index) ++ unbounded.map (·.index) ++ M26Tests.points.map (·.index)).Nodup := by decide +kernel

/-- **None of the four has a result either**, by step M23's check of the derivations. -/
theorem unbounded_excl : ∀ u ∈ unbounded, Excl .nil u.term := by
  intro u hu
  exact M23Round.guards_excl (Option.isNone_iff_eq_none.mp
    (List.all_eq_true.mp (show unbounded.all (fun u => (checkGuards .nil u.term u.derivation).isNone) = true by decide +kernel) u hu))

/-- **A certificate at another request is refused**: each box and each derivation at the next one in its table. -/
theorem wrong_system :
    ((boxes.zip (boxes.drop 1)).all fun (b, c) => !{ c with multipliers := b.multipliers }.verdict.excludes) = true ∧
    ((unbounded.zip (unbounded.drop 1)).all fun (u, w) => (checkGuards .nil w.term u.derivation).isSome) = true := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M26Boxes.boxes_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxes_excl
/--
info: 'Cleap.Bridge.M26Boxes.unbounded_refused' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms unbounded_refused
/--
info: 'Cleap.Bridge.M26Boxes.unbounded_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms unbounded_excl

end Cleap.Bridge.M26Boxes
