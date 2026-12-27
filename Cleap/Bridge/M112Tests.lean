import Cleap.Bridge.M112Store
import Cleap.Bridge.M23Client

/-!
# Cleap.Bridge.M112Tests: the same first refusal, however the lines are looked up (step M112)

doc/TASK-LEAN-AFTER-928.md M112; doc/reports/REPORT-M112.md. The kernel checks every line here. Lines, rows and unknowns are counted from 0.
-/

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M112Store

namespace Cleap.Bridge.M112Tests

/-- `2x + 1 ≤ 2y` and `y ≤ x`, over three unknowns. -/
def rows : List Con := [⟨1, [2, -2, 0], 1⟩, ⟨2, [-1, 1, 0], 0⟩]

/-- All four ways, in one list. The tree that comes with the evidence is the one that `Given.of` writes. -/
def ways (D : Derivation) : List (Option (Option Refused)) := [some (check 3 rows D), some (checkTree 3 rows D), checkGiven 3 rows (.of D), some (checkNear 3 rows D)]

/-- The four agree, always. -/
theorem ways_agree (D : Derivation) : ways D = List.replicate 4 (some (check 3 rows D)) := by
  unfold ways
  rw [checkTree_eq, given_of, checkNear_eq]; rfl

/-- **A shared diamond**: line 0 is used by lines 1 and 2, and both by line 3. -/
def diamond : Derivation :=
  ⟨[⟨.div 2 (.row 0), ([1, -1, 0], 1)⟩, ⟨.sum [(1, .line 0), (1, .row 1)], ([0, 0, 0], 1)⟩, ⟨.sum [(2, .line 0), (2, .row 1)], ([0, 0, 0], 2)⟩, ⟨.sum [(1, .line 1), (1, .line 2)], ([0, 0, 0], 3)⟩], .line 3⟩
/-- `diamond` with other lines, and another end. -/
def with_ (ls : List Line) (last : Src := .line 3) : Derivation := ⟨diamond.lines ++ ls, last⟩
def set (i : Nat) (l : Line) : Derivation := { diamond with lines := diamond.lines.set i l }

/-- Each with what every way says. -/
def cases : List (Derivation × Option Refused) := [
  (diamond, none),
  -- no line at all, and an end that is a row
  (⟨[], .row 0⟩, some (.last (.leftover 1 (-2)))),
  (⟨[], .line 0⟩, some (.last (.notEarlier 0))),
  -- **a malformed line that nothing uses** is refused all the same, and so is one after the end's line
  (with_ [⟨.sum [(-1, .line 0)], ([0, 0, 0], 0)⟩], some (.line 4 (.negative (-1)))),
  (with_ [⟨.sum [(1, .line 0)], ([0, 0, 0], 0)⟩], some (.line 4 (.differs ([1, -1, 0], 1)))),
  -- **a line named too early**: a later one, itself, the last one
  (set 1 ⟨.sum [(1, .line 2)], ([0, 0, 0], 2)⟩, some (.line 1 (.notEarlier 2))),
  (set 2 ⟨.sum [(1, .line 2)], ([0, 0, 0], 2)⟩, some (.line 2 (.notEarlier 2))),
  (set 0 ⟨.sum [(1, .line 3)], ([0, 0, 0], 3)⟩, some (.line 0 (.notEarlier 3))),
  -- **numbers out of range**: a line, a row, an unknown
  (set 3 ⟨.sum [(1, .line 1), (1, .line 40)], ([0, 0, 0], 3)⟩, some (.line 3 (.notEarlier 40))),
  (set 3 ⟨.sum [(1, .line 1), (1, .row 2)], ([0, 0, 0], 3)⟩, some (.line 3 (.noRow 2))),
  (set 3 ⟨.sum [(1, .line 1), (1, .unknown 3)], ([0, 0, 0], 3)⟩, some (.line 3 (.noUnknown 3))),
  -- two wrong lines: the first is named
  (⟨(diamond.lines.set 1 ⟨.div 0 (.line 0), ([0, 0, 0], 1)⟩).set 3 ⟨.sum [(1, .line 9)], ([0, 0, 0], 1)⟩, .line 3⟩, some (.line 1 .byZero)),
  -- **a wrong end**: a line that can hold, a line that isn't there, an unknown
  ({ diamond with last := .line 0 }, some (.last (.leftover 1 (-1)))),
  ({ diamond with last := .line 4 }, some (.last (.notEarlier 4))),
  ({ diamond with last := .unknown 0 }, some (.last (.leftover 0 (-1))))]

theorem same : ∀ c ∈ cases, ways c.1 = List.replicate 4 (some c.2) := by decide +kernel

/-! ## A tree with wrong numbers -/

/-- The two lines of a tree, with a number `k` for the left part. -/
def twig (k : Nat) : Tree := .node k (.node 0 .leaf ⟨.div 2 (.row 0), ([1, -1, 0], 1)⟩ .leaf) ⟨.sum [(1, .line 0), (1, .row 1)], ([0, 0, 0], 1)⟩ .leaf

/-- **It isn't read as another derivation.** With the right number the evidence is accepted, and with a wrong one there is no answer. Without the test of the numbers the first would say that line 0 isn't there. -/
theorem numbers : checkGiven 3 rows ⟨twig 1, .line 1⟩ = some none ∧ checkGiven 3 rows ⟨twig 0, .line 1⟩ = none ∧ checkGiven 3 rows ⟨twig 2, .line 1⟩ = none ∧
    checkBy 3 rows (twig 0).get ⟨(twig 0).toList, .line 1⟩ ≠ check 3 rows ⟨(twig 0).toList, .line 1⟩ := by decide +kernel

/-- Trees of 0 to 40 lines hold their list, with the right numbers and a depth of 6 at most. -/
def depth : Tree → Nat
  | .leaf => 0
  | .node _ l _ r => max (depth l) (depth r) + 1
theorem built : ∀ k < 41, let ls := (List.range k).map fun i => Line.mk (.div i (.row i)) ([], i); let t := Tree.ofList ls
    t.toList = ls ∧ t.sized = some k ∧ depth t ≤ 6 ∧ ∀ i < 43, t.get i = ls[i]? := by decide +kernel

/-! ## At a request

Step M23's evidence that 0 is no result of `oddRest`, by each way. The soundness is that of the check. -/

theorem request (D : Derivation) (v : Cleap.Source.Val .nat) (hv : Cleap.Source.Total v)
    (h : let s := LeastPoint.valueSystem (NegTable.Inp.env M23Client.oddRest.input) M23Client.oddRest.negQuery.body v; checkNear s.1 s.2 D = none) :
    ¬ Cleap.Source.Derives (NegTable.Inp.env M23Client.oddRest.input) M23Client.oddRest.negQuery.body v :=
  value_excl (checkNear_eq.symm.trans h) hv

/-- info: 'Cleap.Bridge.M112Store.checkBy_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkBy_eq
/-- info: 'Cleap.Bridge.M112Store.checkTree_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkTree_eq
/-- info: 'Cleap.Bridge.M112Store.checkGiven_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkGiven_eq
/-- info: 'Cleap.Bridge.M112Store.given_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms given_of
/-- info: 'Cleap.Bridge.M112Store.checkNear_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkNear_eq
/-- info: 'Cleap.Bridge.M112Tests.request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms request

end Cleap.Bridge.M112Tests
