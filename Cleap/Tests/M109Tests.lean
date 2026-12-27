import Cleap.Bridge.M42Tests
import Cleap.Bridge.M109Parents

/-!
# Cleap.Tests.M109Tests: the guards behind a row that can't hold, with any coefficients (step M109)

doc/TASK-LEAN-AFTER-928.md M109; doc/reports/REPORT-M109.md. A row `(cs, k)` says `cs · x + k ≤ 0`. The first unknown `a` stays, `t` is at 1 and `s` at 2. Guards are counted from 0.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M89Stop (never)
open Cleap.Bridge.M109Parents

namespace Cleap.Tests.M109Tests

/-- The numbers of the guards that are named, if all unknowns but the first go in this order. -/
def named (n : Nat) (rows : List Row) (order : List Nat := (List.range n).drop 1) : Option (List Nat) := (support (run 100 n order rows)).map (·.named)

/-- The magnitudes that the unknowns were brought to. -/
def magnitudes (n : Nat) (rows : List Row) : List Nat := (run 100 n ((List.range n).drop 1) rows).chain.magnitudes

/-- These numbers satisfy the rows. -/
abbrev Solved (rows : List Row) (y : List Nat) : Prop := ∀ r ∈ rows, value r y ≤ 0

/-- The rows without the one that has this number. -/
def without (k : Nat) (rows : List Row) : List Row := rows.eraseIdx k

/-! ## Units -/

/-- `a + 2 ≤ t`, `s ≤ t + 5`, `t ≤ s`, `s ≤ a + 1`: the second isn't needed. -/
def units : List Row := [([1, -1, 0], 2), ([0, -1, 1], -5), ([0, 1, -1], 0), ([-1, 0, 1], -1)]

/-- Each is possible by itself, and both orders name the same three. -/
theorem units_named : named 3 units = some [0, 2, 3] ∧ named 3 units [2, 1] = some [0, 2, 3] ∧ magnitudes 3 units = [1, 1] ∧ units.any never = false := by decide +kernel

/-- **Without any one of them there is a solution.** -/
theorem units_needed : Solved (without 0 units) [0, 0, 0] ∧ Solved (without 2 units) [0, 2, 0] ∧ Solved (without 3 units) [0, 2, 2] := by decide +kernel

/-! ## A bound that is tightened -/

/-- `2a + 1 ≤ 2t`, `a ≤ 9`, `2t ≤ 2a + 1`. Without rounding the two bounds of `t` leave `0 ≤ 0`: there is a fraction between them, but no whole number. -/
def tight : List Row := [([2, -2], 1), ([1, 0], -9), ([-2, 2], -1)]

theorem tight_named : named 2 tight = some [0, 2] ∧ magnitudes 2 tight = [2] := by decide +kernel

theorem tight_needed : Solved (without 0 tight) [0, 0] ∧ Solved (without 2 tight) [0, 1] := by decide +kernel

/-! ## Mixed coefficients -/

/-- `a + 3 ≤ t`, `2t ≤ 5s`, `3t ≤ 2a + 2s`, `s ≤ 4`. The bounds of `t` have the factors 1, 2 and 3, and those of `s` have 2 and 5. -/
def mixed : List Row := [([1, -1, 0], 3), ([0, 2, -5], 0), ([-2, 3, -2], 0), ([0, 0, 1], -4)]

theorem mixed_named : named 3 mixed = some [0, 2, 3] ∧ magnitudes 3 mixed = [6, 60] := by decide +kernel

theorem mixed_needed : Solved (without 0 mixed) [0, 0, 0] ∧ Solved (without 2 mixed) [0, 3, 2] ∧ Solved (without 3 mixed) [0, 3, 5] := by decide +kernel

/-! ## Beside a condition on remainders -/

/-- `2a + 1 ≤ 3t ≤ 2a + 1`, `t ≤ s`, `s ≤ a`, `s ≤ 0`. Without `t` there is a condition on the remainder by 3, and beside it stands `2a + 1 ≤ 0`. -/
def beside : List Row := [([2, -3, 0], 1), ([-2, 3, 0], -1), ([0, 1, -1], 0), ([-1, 0, 1], 0), ([0, 0, 1], 0)]

theorem beside_named : named 3 beside [2, 1] = some [0, 2, 4] ∧ (run 100 3 [2, 1] beside).chain.magnitudes = [1] ∧ (run 100 3 [2, 1] beside).out.any never = false := by decide +kernel

theorem beside_needed : Solved (without 0 beside) [0, 0, 0] ∧ Solved (without 2 beside) [1, 1, 0] ∧ Solved (without 4 beside) [1, 1, 1] := by decide +kernel

/-- `2t = 4a + 1` is refused by rounding. **A condition on remainders is never blamed**: `2t = a` with `a = 1` has no solution either, but no row says so. -/
theorem remainder_only : named 2 [([4, -2], 1), ([-4, 2], -1), ([1, 0], -9)] = some [0, 1] ∧ named 2 [([1, -2], 0), ([-1, 2], 0), ([1, 0], -1), ([-1, 0], 1)] = none := by decide +kernel

/-! ## A changed guard -/

/-- The support of `mixed`, as evidence. -/
def why : Support 3 mixed := (support (run 100 3 [1, 2] mixed)).get (by decide +kernel)

theorem why_named : why.named = [0, 2, 3] := by decide +kernel

/-- **The guard that isn't named may change**, here to `t ≤ 7`, and another one may come after. No row is taken out again. -/
def changed : Support 3 [([1, -1, 0], 3), ([0, 1, 0], -7), ([-2, 3, -2], 0), ([0, 0, 1], -4), ([5, 0, -1], 0)] := why.elsewhere (by rw [why_named]; decide)

theorem changed_empty : ∀ z : List Nat, z.length = 3 → ¬ Holds [([1, -1, 0], 3), ([0, 1, 0], -7), ([-2, 3, -2], 0), ([0, 0, 1], -4), ([5, 0, -1], 0)] z := changed.excl

/-- **A changed guard that is named is refused**: with `s ≤ 5` there is a solution. -/
theorem named_changed : (¬ ∀ k ∈ why.named, ([([1, -1, 0], 3), ([0, 2, -5], 0), ([-2, 3, -2], 0), ([0, 0, 1], -5)] : List Row)[k]? = mixed[k]?) ∧
    Solved [([1, -1, 0], 3), ([0, 2, -5], 0), ([-2, 3, -2], 0), ([0, 0, 1], -5)] [0, 3, 5] := by rw [why_named]; decide

/-- The same guards at other numbers are refused too. A caller has to say where they went. -/
theorem moved : ¬ ∀ k ∈ why.named, mixed.reverse[k]? = mixed[k]? := by rw [why_named]; decide

/-! ## Enough, but not always needed -/

/-- `t ≤ a + s + 1`, `3 ≤ t + s`, `a + t ≤ 0`, `s ≤ t`. All four are named, and the last three are enough. -/
def loose : List Row := [([-1, 1, -1], -1), ([0, -1, -1], 3), ([1, 1, 0], 0), ([0, -1, 1], 0)]

theorem loose_named : named 3 loose = some [1, 0, 3, 2] ∧ named 3 (without 0 loose) = some [0, 2, 1] := by decide +kernel

/-! ## No such row -/

/-- **Nothing is blamed** for a system with a solution, for one that is decided only by the search for `a`, and for a stop. -/
theorem silent : named 3 (without 0 mixed) = none ∧ named 2 [([1, -1], 1), ([-1, 1], -1), ([1, 0], -2), ([-1, 0], 3)] = none ∧
    (support (run 0 3 [1] mixed)).isSome = false := by decide +kernel

/-- The numbers behind each row after one step: the free row first, then the upper bounds, then all pairs. There is no sixth row, and nothing is proved about its number. -/
theorem parents_shown : (List.range 5).map (columns 1 mixed).parents = [[3], [1], [2], [0, 1], [0, 2]] ∧ (columns 1 mixed).parents 5 = [1] := by decide +kernel

/-! ## A client on the original term -/

/-- **The term has no total value**, because of three of its four guards. -/
theorem client : Cleap.Bridge.AbsRules.Excl .nil (query 3 mixed) :=
  Support.excl_term (by
    rw [show (system (numIx .nil) 0 (query 3 mixed)).1 = 3 by decide +kernel, show rowsOf (system (numIx .nil) 0 (query 3 mixed)).2 = mixed by decide +kernel]
    exact why)

end Cleap.Tests.M109Tests

/-- info: 'Cleap.Bridge.M109Parents.parents_need' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.parents_need

/-- info: 'Cleap.Bridge.M109Parents.back_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.back_holds

/-- info: 'Cleap.Bridge.M109Parents.back_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.back_length

/-- info: 'Cleap.Bridge.M109Parents.mem_chosen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.mem_chosen

/-- info: 'Cleap.Bridge.M109Parents.Support.elsewhere' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.Support.elsewhere

/-- info: 'Cleap.Bridge.M109Parents.Support.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.Support.excl

/-- info: 'Cleap.Bridge.M109Parents.support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.support

/-- info: 'Cleap.Bridge.M109Parents.support_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.support_iff

/-- info: 'Cleap.Bridge.M109Parents.support_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.support_length

/-- info: 'Cleap.Bridge.M109Parents.Support.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M109Parents.Support.excl_term

/-- info: 'Cleap.Tests.M109Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M109Tests.client
