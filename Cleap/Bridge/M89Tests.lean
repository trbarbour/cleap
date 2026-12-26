import Cleap.Bridge.M42Tests
import Cleap.Bridge.M89Stop

/-!
# Cleap.Bridge.M89Tests: an elimination that ends at a row that can't hold (step M89)

doc/TASK-LEAN-AFTER-811.md M89; doc/reports/REPORT-M89.md. A row `(cs, k)` says `cs · x + k ≤ 0`. The first unknown is the visible one.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (value)
open Cleap.Bridge.M42Thin (simple pointwise)
open Cleap.Bridge.M42Tests (rows)
open Cleap.Bridge.M52Norm (Cleaner ofRule normal around)
open Cleap.Bridge.M89Stop

namespace Cleap.Bridge.M89Tests

/-! ## One row -/

/-- `1 ≤ 0`, `x + y + 1 ≤ 0` and a row without unknowns can't hold. `0 ≤ 0`, `y + 1 ≤ x` and `x ≤ 3` can. -/
theorem nevers : [([0, 0], 1), ([1, 1], 1), ([], 2), ([0, 0], 0), ([-1, 1], 1), ([1, 0], -3)].map never = [true, true, true, false, false, false] := by decide

/-- **Several rows without a common solution, none of which is refused by itself**: `x + 1 ≤ y`, `y ≤ x`. The check is exact for one row only. -/
theorem not_several : look [([1, -1], 1), ([-1, 1], 0)] = none := by rfl

/-! ## Step M52's driver -/

/-- What can be seen of a reply: `complete` with the last rows, `impossible` with the links and the row, or the stop. -/
inductive Shown where
  | complete (out : List Row)
  | impossible (links : Nat) (row : Row)
  | stopped (s : M35Chain.Stop)
  deriving DecidableEq

def shown {R : Cleaner} {n : Nat} {rows : List Row} : Reply R n rows → Shown
  | .complete r => .complete r.out
  | .impossible d => .impossible d.links d.row
  | .stopped s => .stopped s

/-- Step M52's own driver. -/
def before (R : Cleaner) (limit n : Nat) (order : List Nat) (rs : List Row) : Shown := match M52Norm.run R limit n order rs with
  | .ok r => .complete r.out
  | .error s => .stopped s

/-- Both times of looking, with the cleaner `around`. -/
def both (limit n : Nat) (order : List Nat) (rs : List Row) : List Shown :=
  [.made, .cleaned].map fun w => shown (run w (around pointwise) limit n order rs)

/-- `Holds`, as a check. -/
def holds (rs : List Row) (y : List Nat) : Prop := ∀ r ∈ rs, value r y ≤ 0

instance (rs : List Row) (y : List Nat) : Decidable (holds rs y) := inferInstanceAs (Decidable (∀ r ∈ rs, value r y ≤ 0))

/-- `y + 1 ≤ a`, `a + 1 ≤ b`, `b ≤ c · y + k`, and `y + 2t ≤ 5`. Unknowns: `y`, `a`, `b`, `t`. -/
def circle (c k : Int) : List Row := [([1, -1, 0, 0], 1), ([0, 1, -1, 0], 1), ([-c, 0, 1, 0], -k), ([1, 0, 0, 2], -5)]

/-- **Before any link**: `y + a + 1 ≤ 0` is there at the start. The limit 0 stops step M52, and not this driver. -/
theorem at_once : both 0 2 [1] [([-1, 1], 0), ([1, 1], 1)] = [.impossible 0 ([1, 1], 1), .impossible 0 ([1, 1], 1)] ∧
    before (around pointwise) 0 2 [1] [([-1, 1], 0), ([1, 1], 1)] = .stopped (.rows 1 0 1) := ⟨by rfl, by rfl⟩

/-- **After two links**: `y + 2 ≤ y` says `2 ≤ 0`. Step M52 goes on and is stopped by the coefficient of `t`. -/
theorem after_two : both 200 4 [1, 2, 3] (circle 1 0) = [.impossible 2 ([0, 0], 2), .impossible 2 ([0, 0], 2)] ∧
    before (around pointwise) 200 4 [1, 2, 3] (circle 1 0) = .stopped (.unsupported 3 2 ⟨0, 2⟩) := ⟨by rfl, by rfl⟩

/-- **The order decides whether it is seen**: with `t` first, the driver is stopped before the row comes up. So a stop still says nothing. -/
theorem other_order : both 200 4 [3, 1, 2] (circle 1 0) = [.stopped (.unsupported 3 0 ⟨3, 2⟩), .stopped (.unsupported 3 0 ⟨3, 2⟩)] := by rfl

/-- **A neighbour with a solution**: `b ≤ y + 2`. Then the row says `0 ≤ 0`, and the reply is step M52's. -/
theorem neighbour : both 200 4 [1, 2] (circle 1 2) = List.replicate 2 (before (around pointwise) 200 4 [1, 2] (circle 1 2)) ∧
    before (around pointwise) 200 4 [1, 2] (circle 1 2) = .complete [([1, 2], -5)] ∧ holds (circle 1 2) [1, 2, 3, 2] := ⟨by rfl, by rfl, by decide⟩

/-- **A negative coefficient lets the row escape**: `b ≤ 2y` leaves `2 ≤ y`, with the same constant 2. -/
theorem escapes : both 200 4 [1, 2] (circle 2 0) = List.replicate 2 (.complete [([1, 2], -5), ([-1, 0], 2)]) ∧ holds (circle 2 0) [2, 3, 4, 1] := ⟨by rfl, by decide⟩

/-- **The stops are step M52's**: an unknown that isn't there, one that is out already, and the limit. -/
theorem stops : both 200 4 [7] (circle 1 2) = List.replicate 2 (.stopped (.absent 7 0)) ∧ both 200 4 [1, 1] (circle 1 2) = List.replicate 2 (.stopped (.absent 1 1)) ∧
    both 2 4 [1] (circle 1 2) = List.replicate 2 (.stopped (.rows 1 0 4)) := ⟨by rfl, by rfl, by rfl⟩

/-- **Of several such rows a cleaner leaves one at least**: `1 ≤ 0` goes beside `2 ≤ 0`. -/
theorem kept : (around pointwise).clean [([0], 1), ([0], 2)] = [([0], 2)] ∧ (ofRule simple).clean [([0], 1), ([1], 2)] = [([0], 1), ([1], 2)] := by decide

/-! ## Step M53's driver -/

inductive ShownMixed where
  | complete (out : List Row)
  | residual (needs : List M36Even.Need)
  | wide (needed : Nat)
  | absent (x : Nat)
  | impossible (links : Nat)
  deriving DecidableEq

def shownOutcome {n : Nat} {rows : List Row} (o : M53Mixed.Outcome n rows) : ShownMixed := match o.fin with
  | .complete => .complete o.out
  | .residual _ _ l _ _ => .residual l.needs
  | .wide _ needed => .wide needed
  | .absent x => .absent x

/-- This step's driver, and step M53's. -/
def mixed (limit n : Nat) (order : List Nat) (rs : List Row) : ShownMixed × ShownMixed :=
  (match Mixed.run limit n order rs with
    | .reached o => shownOutcome o
    | .impossible d => .impossible d.links, shownOutcome (M53Mixed.run limit n order rs))

/-- The same circle. Step M53 takes `t` out too, and completes. The reader has to look at the last rows to see that they can't hold. -/
theorem mixed_two : mixed 200 4 [1, 2, 3] (circle 1 0) = (.impossible 2, .complete [([-1], 0), ([-1], 1), ([0], 2), ([1], -5)]) := by rfl

/-- `y ≤ 2x`, `y + 2x ≤ 5`, `3 ≤ 2x`, `2x ≤ k`. Unknowns: `y`, `x`. -/
def parity (k : Int) : List Row := [([1, -2], 0), ([1, 2], -5), ([0, -2], 3), ([0, 2], -k)]

/-- **Beside a condition on remainders**: `3 ≤ 2x ≤ 3` leaves `4 ≤ 3`, among other needs. Step M53 ends with the condition. With `2x ≤ 4` there is a solution. -/
theorem beside : (mixed 200 2 [1] (parity 3)).1 = .impossible 1 ∧ (match (mixed 200 2 [1] (parity 3)).2 with | .residual _ => true | _ => false) = true ∧
    (mixed 200 2 [1] (parity 4)).1 = (mixed 200 2 [1] (parity 4)).2 ∧ holds (parity 4) [1, 2] := ⟨by rfl, by rfl, by rfl, by decide⟩

theorem mixed_stops : mixed 0 2 [1] [([1, 1], 1)] = (.impossible 0, .wide 1) ∧ mixed 200 4 [7] (circle 1 2) = (.absent 7, .absent 7) ∧
    mixed 2 4 [1] (circle 1 2) = (.wide 4, .wide 4) ∧ mixed 200 4 [1, 2] (circle 2 0) = (.complete [([1, 2], -5), ([-2, 0], 0), ([-2, 0], 1), ([-1, 0], 2)], .complete [([1, 2], -5), ([-2, 0], 0), ([-2, 0], 1), ([-1, 0], 2)]) := by
  exact ⟨by rfl, by rfl, by rfl, by rfl⟩

/-! ## A client on the original term -/

/-- The circle as the guards of a term. -/
def guards : Guards := [([1, -1, 0, 0], 1), ([0, 1, -1, 0], 1), ([-1, 0, 1, 0], 0), ([1, 0, 0, 2], -5)]

/-- **The term has no result**, from a run that step M52 ends with a stop. -/
theorem term_excl : Cleap.Bridge.AbsRules.Excl .nil (query 4 guards) := by
  have h : shown (run .made (around pointwise) 200 (system (numIx .nil) 0 (query 4 guards)).1 [1, 2, 3] (rows 4 guards)) = .impossible 2 ([0, 0], 2) := by rfl
  cases hr : run .made (around pointwise) 200 (system (numIx .nil) 0 (query 4 guards)).1 [1, 2, 3] (rows 4 guards) with
  | impossible d => exact d.excl_term
  | complete _ | stopped _ => rw [hr] at h; cases h

/-- The same from step M53's rows. -/
theorem term_excl_mixed : Cleap.Bridge.AbsRules.Excl .nil (query 4 guards) := by
  cases hr : Mixed.run 200 (system (numIx .nil) 0 (query 4 guards)).1 [1, 2, 3] (rows 4 guards) with
  | impossible d => exact d.excl_term
  | reached _ =>
    have h : (match Mixed.run 200 (system (numIx .nil) 0 (query 4 guards)).1 [1, 2, 3] (rows 4 guards) with | .impossible _ => true | _ => false) = true := by rfl
    rw [hr] at h; cases h

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M89Stop.never_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.never_iff
/-- info: 'Cleap.Bridge.M89Stop.run_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.run_same
/-- info: 'Cleap.Bridge.M89Stop.run_solution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.run_solution
/-- info: 'Cleap.Bridge.M89Stop.run_when' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.run_when
/-- info: 'Cleap.Bridge.M89Stop.run_clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.run_clear
/-- info: 'Cleap.Bridge.M89Stop.Dead.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.Dead.excl
/-- info: 'Cleap.Bridge.M89Stop.Dead.derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.Dead.derivation
/-- info: 'Cleap.Bridge.M89Stop.Mixed.run_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.Mixed.run_same
/-- info: 'Cleap.Bridge.M89Stop.Mixed.Dead.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.Mixed.Dead.excl
/-- info: 'Cleap.Bridge.M89Stop.Mixed.Dead.derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.Mixed.Dead.derivation
/-- info: 'Cleap.Bridge.M89Stop.Dead.excl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.Dead.excl_term
/-- info: 'Cleap.Bridge.M89Stop.around_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms M89Stop.around_keeps

end Cleap.Bridge.M89Tests
