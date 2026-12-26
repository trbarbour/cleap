import Cleap.Bridge.M41Tests
import Cleap.Bridge.M87Run

/-!
# Cleap.Bridge.M87Tests: divisions without a remainder, and tables where one is lost (step M87)

doc/TASK-LEAN-AFTER-811.md M87; doc/reports/REPORT-M87.md. The kernel runs the pivots and the finders here.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M30Bound (Eqn Tab start)
open Cleap.Bridge.M34Tests (stalled)
open Cleap.Bridge.M57Bits (Wide)
open Cleap.Bridge.M87Exact Cleap.Bridge.M87Run

namespace Cleap.Bridge.M87Tests

/-- The denominator, and each equation with its constant last. -/
def numbers (t : Tab) : Int × List (List Int × Int) := (t.den, t.eqns.map fun r => (r.entries, r.const))

/-! ## Two pivots by hand -/

/-- Three facts. The first two say the same and have different owners. -/
def first : Tab := start 2 [(.row 0, ([-2, 3], 1)), (.row 1, ([-2, 3], 1)), (.row 2, ([3, 5], -4))]

/-- After a pivot on the negative entry -2, the denominator is 2, and the copy has become 0 but for its place in the column. -/
def second : Tab := first.pivot ⟨.row 0, [-2, 3], -1⟩ 0

/-- **A second pivot with a denominator that isn't 1**, on 19. All its divisions by 2 are exact. So is the one on a negative entry of the first equation. -/
theorem two_pivots :
    numbers second = (2, [([-1, -3], 1), ([-2, 0], 0), ([3, 19], 5)]) ∧
    (pivot? second ⟨.row 2, [3, 19], 5⟩ 1).map numbers = some (19, [([-5, 3], 17), ([-19, 0], 0), ([3, 2], 5)]) ∧
    (pivot? second ⟨.unknown 0, [-1, -3], 1⟩ 1).map numbers = some (3, [([1, -2], -1), ([-3, 0], 0), ([-5, 19], 17)]) := by decide +kernel

/-- The same without a run of the kernel, for **every** entry of `second` other than 0. -/
theorem second_good : Good second :=
  (start_good (by decide)).pivot (List.mem_of_getElem? (i := 0) rfl) (by decide)

/-- **A sum of step M41 in the table.** `a + b` is a combination of an equation and of the denominator times a column. -/
theorem sum_good : Good { second with eqns := second.eqns ++ [M41Pair.objective 2 second [(1, 0), (1, 1)]] } ∧
    numbers ⟨1, [], [M41Pair.objective 2 second [(1, 0), (1, 1)]]⟩ = (1, [([-1, -5], 1)]) :=
  ⟨second_good.objective 2 _, by decide +kernel⟩

/-- **Two equations with one owner.** Step M30 replaces both by the pivot's, although their numbers differ. The divisions stay exact, whatever the table then means. -/
theorem same_owner :
    let t : Tab := start 2 [(.row 0, ([2, 3], -1)), (.row 0, ([5, 7], -1)), (.row 1, ([3, 4], -5))]
    (pivot? t ⟨.row 0, [2, 3], 1⟩ 0).map numbers = some (2, [([1, 3], 1), ([1, 3], 1), ([-3, -1], 7)]) ∧
    ((pivot? t ⟨.row 0, [2, 3], 1⟩ 0).bind fun u => pivot? u ⟨.unknown 0, [1, 3], 1⟩ 1).isSome = true := by decide +kernel

/-! ## Whole runs -/

/-- The restarts with more facts, and the pivots, of the finder that stops at a remainder. -/
def work (n : Nat) (s : Guards) : Option (Nat × Nat) :=
  let e := query n s
  (find? {} (system (numIx .nil) 0 e).1 (system (numIx .nil) 0 e).2).map fun r => (r.2.rounds, r.2.pivots)

/-- **A run with restarts**: in `stalled` each half starts again once with more facts, so there are four tables with the denominator 1, and 20 pivots. -/
theorem restarts : work 2 stalled = some (2, 20) := by decide +kernel

/-- **For a client**: whatever the guards are, the finder that stops at a remainder answers as step M41's does. -/
theorem client (lim : M41Pair.Limits) (n : Nat) (s : Guards) :
    find? lim (system (numIx .nil) 0 (query n s)).1 (system (numIx .nil) 0 (query n s)).2 = some (M41Pair.seek lim .nil (query n s)) := seek_exact lim

/-! ## Tables that no run reaches -/

/-- **A denominator from nowhere.** The table has its shape, and one pivot loses a remainder: `(0 · 1 - 1 · 1) / 2`. -/
def arbitrary : Tab := ⟨2, [.unknown 0], [⟨.row 0, [1], 1⟩, ⟨.row 1, [1], 0⟩]⟩

theorem arbitrary_fails : Wide arbitrary ∧ pivot? arbitrary ⟨.row 0, [1], 1⟩ 0 = none ∧
    numbers (arbitrary.pivot ⟨.row 0, [1], 1⟩ 0) = (1, [([2], 1), ([-1], -1)]) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold Wide; decide

/-- So the shape isn't enough, and the hypothesis `Good` can't be left out. -/
theorem arbitrary_bad : ¬ Good arbitrary := fun h => by
  have h1 := (pivot_exact h (p := ⟨.row 0, [1], 1⟩) (q := 0) (List.mem_of_getElem? (i := 0) rfl) (by decide)).1
  rw [arbitrary_fails.2.1] at h1; cases h1

/-- **All minors of order 2 are divisible by the denominator 4**, but the one of order 3 is 8 and not divisible by 16. -/
def squares : Tab := ⟨4, [.unknown 0, .unknown 1], [⟨.row 0, [2, 0], 0⟩, ⟨.row 1, [0, 2], 0⟩, ⟨.row 2, [0, 0], 2⟩]⟩

/-- **The first pivot is exact, whichever entry it takes, and the next isn't.** So a proof has to follow the minors of all orders, or other facts about the run. -/
theorem squares_fail :
    exact squares ⟨.row 0, [2, 0], 0⟩ 0 = true ∧ exact squares ⟨.row 1, [0, 2], 0⟩ 1 = true ∧
    (pivot? squares ⟨.row 0, [2, 0], 0⟩ 0).map numbers = some (2, [([4, 0], 0), ([0, 1], 0), ([0, 0], 1)]) ∧
    ((pivot? squares ⟨.row 0, [2, 0], 0⟩ 0).bind fun t => pivot? t ⟨.row 1, [0, 1], 0⟩ 1).isNone = true := by decide +kernel

/-- **Guards of different lengths**: `b + 1 ≤ 2a`, `0 ≤ a` with one coefficient, and `b ≤ 0`. The first pivot cuts equations to the shorter length. -/
def ragged : List Con := [⟨0, [-2, 1], 1⟩, ⟨0, [-1], 0⟩, ⟨0, [0, 1], 0⟩]

/-- **The finder loses a remainder there**, and with the missing 0 it doesn't. No request has such guards (`system_length`), and a point is tried in the guards before it is a reply. -/
theorem ragged_fails : find? {} 2 ragged = none ∧ (M41Pair.find {} 2 ragged).1.solves = true ∧
    (find? {} 2 [⟨0, [-2, 1], 1⟩, ⟨0, [-1, 0], 0⟩, ⟨0, [0, 1], 0⟩]).isSome = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  have h : (find? {} 2 ragged).isNone = true := by decide +kernel
  exact Option.isNone_iff_eq_none.mp h

/-- **A pivot on 0** is refused as well. -/
theorem zero_refused : (pivot? first ⟨.row 0, [0, 3], -1⟩ 0).isNone = true := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M87Exact.Whole.exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Exact.Whole.exact
/--
info: 'Cleap.Bridge.M87Exact.Whole.pivot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Exact.Whole.pivot
/--
info: 'Cleap.Bridge.M87Exact.start_good' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Exact.start_good
/--
info: 'Cleap.Bridge.M87Exact.Good.pivot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Exact.Good.pivot
/--
info: 'Cleap.Bridge.M87Exact.Good.sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Exact.Good.sub
/--
info: 'Cleap.Bridge.M87Exact.Good.objective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Exact.Good.objective
/--
info: 'Cleap.Bridge.M87Run.pivot_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.pivot_exact
/--
info: 'Cleap.Bridge.M87Run.settle_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.settle_exact
/--
info: 'Cleap.Bridge.M87Run.bound_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.bound_exact
/--
info: 'Cleap.Bridge.M87Run.first_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.first_exact
/--
info: 'Cleap.Bridge.M87Run.find_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.find_exact
/--
info: 'Cleap.Bridge.M87Run.seek_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.seek_exact
/--
info: 'Cleap.Bridge.M87Run.seekValue_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M87Run.seekValue_exact
/--
info: 'Cleap.Bridge.M87Tests.arbitrary_bad' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_bad
/--
info: 'Cleap.Bridge.M87Tests.squares_fail' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms squares_fail
/--
info: 'Cleap.Bridge.M87Tests.ragged_fails' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ragged_fails

end Cleap.Bridge.M87Tests
