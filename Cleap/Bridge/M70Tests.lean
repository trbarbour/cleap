import Cleap.Bridge.M21Client
import Cleap.Bridge.M70Probe

/-!
# Cleap.Bridge.M70Tests: a search for a contradiction before any elimination (step M70)

doc/TASK-LEAN-AFTER-726.md M70; doc/reports/REPORT-M70.md. A guard is its coefficients, in the order of the unknowns, and its constant. The first unknown is the
one whose values are asked for, and the others are hidden.
-/

open Cleap.Source (Derives Total)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop)
open Cleap.Bridge.M53Mixed (Chain End)
open Cleap.Bridge.M70Before
open Cleap.Bridge.M70Probe

namespace Cleap.Bridge.M70Tests

/-- A reply without its proofs. -/
inductive Shown where
  | excluded (lines : List Line) (last : Src)
  | point (y : List Nat)
  | stopped (why : Stop)
  deriving DecidableEq, Repr

def guards (n : Nat) (s : Guards) : List Con := (system (numIx .nil) 0 (query n s)).2

def shown (divide : Bool) (n : Nat) (s : Guards) (steps : Nat := 20) : Shown × Nat :=
  let (r, used) := probe divide steps n (guards n s)
  (match r with | .excluded D _ => .excluded D.lines D.last | .point y _ _ => .point y | .stopped w => .stopped w, used)

/-- How step M53's chain ends that takes out the unknowns in `order`. -/
inductive Ended where
  | complete
  | residual (at_ : Nat)
  | other
  deriving DecidableEq, Repr

def ended (n : Nat) (order : List Nat) (s : Guards) : Ended × List Row :=
  let o := M53Mixed.run 100 n order (M25Box.rowsOf (guards n s))
  (match o.fin with | .complete => .complete | .residual x .. => .residual x | _ => .other, o.out)

/-! ## The elimination stalls, and the search answers -/

/-- `a ≤ 2t`, `3t ≤ b`, `2b + 1 ≤ 3a`. -/
def stalls : Guards := [([1, 0, -2], 0), ([0, -1, 3], 0), ([-3, 2, 0], 1)]

/-- **Both orders end with a condition on remainders**: the first unknown can go, and the second one can't. -/
theorem stalls_chain : (ended 3 [1, 2] stalls).1 = .residual 2 ∧ (ended 3 [2, 1] stalls).1 = .residual 2 := by decide +kernel

/-- **The sum of 2, 1 and 3 times the rows says `1 ≤ 0`.** It takes two steps of the simplex method, and `t` is never chosen. -/
theorem stalls_found : shown false 3 stalls = (.excluded [⟨.sum [(2, .row 1), (1, .row 2), (3, .row 0)], ([0, 0, 0], 1)⟩] (.line 0), 2) := by decide +kernel

/-- So the original term has no total value. -/
theorem stalls_excl : Cleap.Bridge.AbsRules.Excl .nil (query 3 stalls) := probe_excl (divide := false) (steps := 2) (by decide +kernel)

/-- One step isn't enough, and then nothing is said. -/
theorem stalls_short : shown false 3 stalls 1 = (.stopped .pivots, 1) := by decide +kernel

/-- **The neighbour with a solution**: `2b ≤ 3a`. -/
def loose : Guards := [([1, 0, -2], 0), ([0, -1, 3], 0), ([-3, 2, 0], 0)]

theorem loose_point : shown false 3 loose = (.point [0, 0, 0], 0) := by decide +kernel

/-- **One sign changed**, `-3t ≤ b`: no contradiction is found, and there is none. -/
def signed : Guards := [([1, 0, -2], 0), ([0, -1, -3], 0), ([-3, 2, 0], 1)]

theorem signed_open : shown false 3 signed = (.stopped .closed, 2) ∧ M25Box.Holds (pairs (guards 3 signed)) [1, 0, 1] := by
  constructor
  · decide +kernel
  · unfold M25Box.Holds; decide +kernel

/-- **The old multipliers are refused for it**, since `t` is left with -9. -/
theorem signed_refused : check 3 (guards 3 signed) ⟨[⟨.sum [(2, .row 1), (1, .row 2), (3, .row 0)], ([0, 0, 0], 1)⟩], .line 0⟩ ≠ none := by decide +kernel

/-! ## Rows without unknowns -/

/-- `1 ≤ 0`, beside two unknowns that no guard has. -/
theorem constant : shown false 2 [([0, 0], 1)] = (.excluded [⟨.sum [(1, .row 0)], ([0, 0], 1)⟩] (.line 0), 0) ∧
    shown true 2 [([0, 0], 1)] = shown false 2 [([0, 0], 1)] ∧ shown false 2 [([0, 0], 0)] = (.point [0, 0], 0) := by decide +kernel

theorem empty : shown false 0 [] = (.point [], 0) ∧ shown true 0 [] = (.point [], 0) := by decide +kernel

/-! ## Rounding -/

/-- `2a = 7`. -/
def odd : Guards := [([2], -7), ([-2], 7)]

/-- **No sum of the rows is a contradiction**, for 7/2 satisfies them. Each row divided by 2 gives `a ≤ 3` and `4 ≤ a`. -/
theorem odd_rounds : shown false 1 odd = (.stopped .closed, 1) ∧
    shown true 1 odd = (.excluded [⟨.div 2 (.row 0), ([1], -3)⟩, ⟨.div 2 (.row 1), ([-1], 4)⟩, ⟨.sum [(1, .line 0), (1, .line 1)], ([0], 1)⟩] (.line 2), 1) := by
  decide +kernel

theorem odd_excl : Cleap.Bridge.AbsRules.Excl .nil (query 1 odd) := probe_excl (divide := true) (steps := 1) (by decide +kernel)

/-- `2a = 8`. -/
theorem even : shown true 1 [([2], -8), ([-2], 8)] = (.point [4], 1) := by decide +kernel

/-- `a = 2t` and `a = 1`. -/
def late : Guards := [([1, -2], 0), ([-1, 2], 0), ([1, 0], -1), ([-1, 0], 1)]

/-- **Dividing the guards isn't enough where only a sum can be divided**: here `2t ≤ 1`, from two of them. Step M30's finder has more rounds and finds it. -/
theorem late_open : shown true 2 late = (.stopped .closed, 2) ∧ (M30Bound.find {} 2 (guards 2 late)).1.excludes = true := by decide +kernel

/-! ## What a completed chain says and the search doesn't -/

/-- `s ≤ t`, `t + s ≤ a`, `1 ≤ s`, with `t` before `s`. -/
def atLeastTwo : Guards := [([0, -1, 1], 0), ([-1, 1, 1], 0), ([0, 0, -1], 1)]

/-- **The chain gives all values of the term, 2 and more. The search gives one point.** -/
theorem values : ended 3 [2, 1] atLeastTwo = (.complete, [([-1], 0), ([-1], 1), ([-1], 0), ([-1], 1), ([-1], 1), ([-1], 2)]) ∧
    shown false 3 atLeastTwo = (.point [2, 1, 1], 3) := by decide +kernel

/-- The same with `a ≤ 1`. -/
def atMostOne : Guards := atLeastTwo ++ [([1, 0, 0], -1)]

/-- **A completed chain with a contradiction still has rows, not an answer.** Someone has to look for it there, and it was in the original rows as well. -/
theorem still_rows : (ended 3 [2, 1] atMostOne).1 = .complete ∧ (ended 3 [2, 1] atMostOne).2.length = 7 ∧
    shown false 3 atMostOne = (.excluded [⟨.sum [(1, .row 3), (1, .row 1), (1, .row 0), (2, .row 2)], ([0, 0, 0], 1)⟩] (.line 0), 3) := by decide +kernel

/-- **From the last rows back to the original ones**, by the general theorem: `2 ≤ a` and `a ≤ 1` contradict each other after the chain, so there is a derivation before it. -/
theorem back_again : ∃ D, check 3 (guards 3 atMostOne) D = none :=
  derivation_back (by decide +kernel) (M53Mixed.run 100 3 [2, 1] (pairs (guards 3 atMostOne))).chain
    ⟨⟨[⟨.sum [(1, .row 0), (1, .row 6)], ([0], 1)⟩], .line 0⟩, by decide +kernel⟩

/-- **After an answer no outcome has a point**, whatever its order, its limit and its end. -/
theorem no_point (order : List Nat) (limit : Nat) (y : List Nat) (hy : y.length = (M53Mixed.run limit 3 order (pairs (guards 3 stalls))).size) :
    ¬ (M53Mixed.run limit 3 order (pairs (guards 3 stalls))).Holds y :=
  nothing_left (D := ⟨[⟨.sum [(2, .row 1), (1, .row 2), (3, .row 0)], ([0, 0, 0], 1)⟩], .line 0⟩) (by decide +kernel) _ y hy

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M70Before.derivation_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Before.derivation_iff

/-- info: 'Cleap.Bridge.M70Before.derivation_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Before.derivation_back

/-- info: 'Cleap.Bridge.M70Before.nothing_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Before.nothing_left

/-- info: 'Cleap.Bridge.M70Probe.probe_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Probe.probe_first

/-- info: 'Cleap.Bridge.M70Probe.probe_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Probe.probe_excl

/-- info: 'Cleap.Bridge.M70Probe.probe_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Probe.probe_result

/-- info: 'Cleap.Bridge.M70Tests.stalls_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Tests.stalls_excl

/-- info: 'Cleap.Bridge.M70Tests.odd_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Tests.odd_excl

/-- info: 'Cleap.Bridge.M70Tests.back_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M70Tests.back_again

end Cleap.Bridge.M70Tests
