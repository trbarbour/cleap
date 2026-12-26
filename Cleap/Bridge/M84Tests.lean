import Cleap.Bridge.M84Once
import Cleap.Bridge.M21Client

/-!
# Cleap.Bridge.M84Tests: the search by cases with each point worked out once (step M84)

doc/TASK-LEAN-AFTER-811.md M84. Each kind of end by the kernel, a certificate that the check refuses, small budgets, a repair that shares too much, and a client that reads the reply on the
original term. How often `solve` runs is counted outside (`scripts/m84`).
-/

open Cleap.Bridge.LeastPoint
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M84Once

namespace Cleap.Bridge.M84Tests

/-- Rows as constraints, numbered from 1. -/
def cons (rs : Guards) : List Con := rs.zipIdx.map fun (r, i) => ⟨i + 1, r.1, r.2⟩

/-- `s ≤ a + b` with `a ≤ p` and `b ≤ q`. -/
def part (s p q : Int) : Guards := [([-1, -1], s), ([1, 0], -p), ([0, 1], -q)]

/-- `s ≤ a + b` and `s ≤ c + d` with `a + c ≤ h` and `b + d ≤ h`. -/
def nested (s h : Int) : Guards := [([-1, -1, 0, 0], s), ([0, 0, -1, -1], s), ([1, 0, 1, 0], -h), ([0, 1, 0, 1], -h)]

/-- `s ≤ a + b + c` with each at most `h`. -/
def three (s h : Int) : Guards := [([-1, -1, -1], s), ([1, 0, 0], -h), ([0, 1, 0], -h), ([0, 0, 1], -h)]

/-! ## Each kind of end -/

/-- **Numbers**: at the first point, after a split, by the second trial and by the last one. -/
theorem numbers :
    searchFromOnce 2 (cons (part 0 1 1)) = .found [0, 0] ∧ searchFromOnce 2 (cons (part 2 1 1)) = .found [1, 1] ∧ searchFromOnce 3 (cons (three 3 1)) = .found [1, 1, 1] ∧
    searchFromOnce 3 (cons (three 100 40)) = .found [20, 40, 40] := by decide +kernel

/-- **A refutation**: at once by a guard that nothing can raise, and by cases. -/
theorem refuted :
    searchFromOnce 1 (cons [([-1], 2), ([1], -1)]) = .refuted [.climb] ∧ refuteOnce 1 (cons [([-1], 2), ([1], -1)]) = none ∧
    refuteOnce 2 (cons (part 3 1 1)) = some [.split 0 false, .climb, .climb, .climb, .climb] := by decide +kernel

/-- **An open search**, with its first reason and the number of cases left. It gives no tree, and the absence of one means nothing. -/
theorem stopped :
    searchFromOnce 3 (cons (three 100 33)) = .undecided (.pushesMore 1 [0, 0, 0]) 1 ∧ searchFromOnce 2 (cons (part 100 10 10)) = .undecided (.tooWide 1 100 100 101 [0, 0]) 1 ∧
    verdict 2 (cons (part 100 10 10)) = (none, false) ∧ verdict 2 (cons (part 2 1 1)) = (none, true) := by decide +kernel

/-- **Small budgets**: no point, and too few for the tree. What is left without budget is still counted. -/
theorem small :
    searchOnce 0 0 0 0 0 2 (cons (part 3 1 1)) = .undecided .spent 1 ∧ searchOnce 3 0 0 0 0 2 (cons (part 3 1 1)) = .undecided .spent 2 ∧
    searchOnce 5 0 0 0 0 2 (cons (part 3 1 1)) = .refuted [.split 0 false, .climb, .climb, .climb, .climb] := by decide +kernel

/-! ## The rows of a tree -/

/-- **A tree in words**, with a split in each case of the first one. -/
theorem words : explainOnce 2 (cons (part 2 0 1)) =
    some [.split 0 1 2 3 [0, 0], .clash 1 3 [2, 0], .clash 1 2 [1, 1], .clash 1 2 [0, 2]] := by decide +kernel

/-- **What the check refuses gets the same rows**: a clash where there is none, a split of a guard that isn't there, and a node too many. The first refusal leaves no points, so no node after it has
a row. -/
theorem refused :
    let gs := cons (part 2 1 1)
    let wrong : List (List Step) := [[.climb, .climb], [.split 9 false, .climb], [.split 0 false, .climb, .climb, .climb, .climb]]
    wrong.map (casesOk gs · [[0, 0]]) = [false, false, false] ∧ wrong.map (rowsOnce gs · [(0, [0, 0])]) = wrong.map (LeastPoint.rows gs · [(0, [0, 0])]) ∧
    wrong.map (fun ss => (rowsOnce gs ss [(0, [0, 0])]).length) = [0, 0, 3] := by decide +kernel

/-- **What must not be shared**: the pass is the same for each trial, and the proposals aren't. The first trial has none for three unknowns, and the second one finds the numbers. -/
theorem other_proposals :
    let r := scan (cons (three 3 1)) points [[0, 0, 0]]
    r.trials Con.tries = [] ∧ (r.trials Con.both).length = 1 ∧ searchOnce points trials 0 0 0 3 (cons (three 3 1)) = .undecided (.pushesMore 1 [0, 0, 0]) 1 := by decide +kernel

/-! ## A client on the original term -/

/-- The system that Lean builds from a term is the one of its rows. -/
theorem nested_excl : Cleap.Bridge.AbsRules.Excl .nil (query 4 (nested 3 2)) :=
  have h : (treeOnce .nil (query 4 (nested 3 2))).isSome = true := by decide +kernel
  treeOnce_excl (Option.some_get h).symm

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M84Once.rowsOnce_same' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M84Once.rowsOnce_same
/--
info: 'Cleap.Bridge.M84Once.searchOnce_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M84Once.searchOnce_same
/--
info: 'Cleap.Bridge.M84Once.refuteOnce_same' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms M84Once.refuteOnce_same
/--
info: 'Cleap.Bridge.M84Once.verdict_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M84Once.verdict_same
/--
info: 'Cleap.Bridge.M84Once.explainOnce_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M84Once.explainOnce_same
/--
info: 'Cleap.Bridge.M84Once.treeOnce_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M84Once.treeOnce_excl

end Cleap.Bridge.M84Tests
