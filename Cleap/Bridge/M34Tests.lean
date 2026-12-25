import Cleap.Bridge.M25Box
import Cleap.Bridge.M30Tests
import Cleap.Bridge.M34Find

/-!
# Cleap.Bridge.M34Tests: certificates that split an unknown (step M34)

doc/TASK-LEAN-AFTER-588.md M34; doc/reports/REPORT-M34.md. The kernel runs the check and the finder here. `scripts/m34` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Derivation Src)
open Cleap.Bridge.M34Split
open Cleap.Bridge.M34Find

namespace Cleap.Bridge.M34Tests

def rowsOf (n : Nat) (s : Guards) : List Con := (system (numIx .nil) 0 (query n s)).2

def tree? {n : Nat} {gs : List Con} : Reply n gs → Option Tree
  | .excluded T _ => some T
  | _ => none

def point? {n : Nat} {gs : List Con} : Reply n gs → Option (List Nat)
  | .point y .. => some y
  | _ => none

def stop? {n : Nat} {gs : List Con} : Reply n gs → Option Stop
  | .stopped w => some w
  | _ => none

/-! ## The example where step M30 stops -/

/-- `3a + 4b ≥ 8`, `3a + 2b ≤ 7` and `3b + 2 ≤ 5a`, for which `M30Tests.stops` proves both that the finder stops and that there is no result. -/
abbrev stalled : Guards := M30Tests.unsolvable

/-- For `b ≤ 0`: twice that, and the first two guards. The new row has the place 3, after the guards. -/
def low : Tree := .leaf ⟨[⟨.sum [(2, .row 3), (1, .row 0), (1, .row 1)], ([0, 0], 1)⟩], .line 0⟩

/-- For `b ≥ 1`: then `3a ≤ 5`, so `a ≤ 1`, and the other two guards need more. -/
def high : Tree :=
  .leaf ⟨[⟨.sum [(2, .row 3), (1, .row 1)], ([3, 0], -5)⟩, ⟨.div 3 (.line 0), ([1, 0], -1)⟩,
    ⟨.sum [(4, .row 2), (3, .row 0), (29, .line 1)], ([0, 0], 3)⟩], .line 2⟩

/-- **One split settles it.** The finder has this tree, with one split allowed, and none without. -/
theorem one_split :
    stop? (seek { splits := 0 } .nil (query 2 stalled)).1 = some (.splits .closed) ∧
    tree? (seek { splits := 1 } .nil (query 2 stalled)).1 = some (.split 1 0 low high) ∧
    (Tree.split 1 0 low high).size = ⟨1, 4, 11, 1⟩ := by decide +kernel

theorem stalled_excl : Excl .nil (query 2 stalled) := guards_excl (T := .split 1 0 low high) (by decide +kernel)

/-- **But no split is needed.** Step M23's format has a derivation as well, in five lines: `a + b ≥ 3` and `a + b ≤ 2`. So what the split adds here is a
way to find an exclusion, and not an exclusion that the format lacked. -/
def straight : Derivation :=
  ⟨[⟨.sum [(8, .row 0), (1, .row 2)], ([-29, -29], 66)⟩, ⟨.div 29 (.line 0), ([-1, -1], 3)⟩,
    ⟨.sum [(8, .row 1), (1, .row 2)], ([19, 19], -54)⟩, ⟨.div 19 (.line 2), ([1, 1], -2)⟩, ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0], 1)⟩], .line 4⟩

theorem stalled_straight : M23Round.checkGuards .nil (query 2 stalled) straight = none := by decide +kernel

/-! ## Trees that are refused -/

/-- **The sides exchanged.** Each derivation is right for its own side only. -/
theorem exchanged : checkGuards .nil (query 2 stalled) (.split 1 0 high low) =
    some (.onBelow (.leaf (.line 0 (.differs ([3, 4], -7))))) := by decide +kernel

/-- **Another number**, one more or less than the derivations are for, moves the rows, and a line no longer says what follows. -/
theorem other_number :
    checkGuards .nil (query 2 stalled) (.split 1 1 low high) = some (.onBelow (.leaf (.line 0 (.differs ([0, 0], -1))))) := by decide +kernel

/-- **No unknown has this position**, with both sides the same, or right for another unknown. -/
theorem no_unknown :
    checkGuards .nil (query 2 stalled) (.split 2 0 low high) = some (.noUnknown 2) ∧
    checkGuards .nil (query 2 stalled) (.split 0 0 low high) = some (.onBelow (.leaf (.line 0 (.differs ([2, -2], 1))))) := by decide +kernel

/-- **Another request**: the second guard one looser, or the guards in another order. -/
theorem other_request :
    checkGuards .nil (query 2 (stalled.set 1 ([3, 2], -8))) (.split 1 0 low high) = some (.onBelow (.leaf (.line 0 (.differs ([0, 0], 0))))) ∧
    (checkGuards .nil (query 2 stalled.reverse) (.split 1 0 low high)).isSome = true := by decide +kernel

/-- `a = 2`. -/
def two : Guards := [([1], -2), ([-1], 2)]

/-- `a ≤ 1` and `a ≥ 3` are both impossible, **and nobody looked at 2**. -/
def upTo1 : Derivation := ⟨[⟨.sum [(1, .row 1), (1, .row 2)], ([0], 1)⟩], .line 0⟩
def from3 : Derivation := ⟨[⟨.sum [(1, .row 0), (1, .row 2)], ([0], 1)⟩], .line 0⟩

/-- **The missing number.** Both derivations are right for the sides they are about. A tree can't say what its sides are, so the check asks for `a ≥ 2`
and refuses. No other tree is accepted either, because 2 is a solution. -/
theorem missing_number :
    M23Round.check 1 (rowsOf 1 two ++ [atMost 1 0 1]) upTo1 = none ∧ M23Round.check 1 (rowsOf 1 two ++ [atLeast 1 0 2]) from3 = none ∧
    checkGuards .nil (query 1 two) (.split 0 1 (.leaf upTo1) (.leaf from3)) = some (.onAbove (.leaf (.line 0 (.differs ([0], 0))))) ∧
    checkGuards .nil (query 1 two) (.split 0 2 (.leaf upTo1) (.leaf from3)) = some (.onBelow (.leaf (.line 0 (.differs ([0], 0))))) ∧
    ∀ T, (checkGuards .nil (query 1 two) T).isSome = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    check_of_sol (y := [2]) (List.all_eq_true.mp (by decide +kernel : (rowsOf 1 two).all (·.holds [2]) = true))⟩

/-! ## A side that is left open -/

/-- `stalled` with the second guard one looser, `3a + 2b ≤ 8`: 2 and 1 is a solution. -/
def looser : Guards := stalled.set 1 ([3, 2], -8)

/-- **One side excluded says nothing about the whole**: with `b ≤ 0` there is no solution, and `b = 1` has one. -/
theorem one_side :
    (find { splits := 0 } 2 (below 2 1 0 (rowsOf 2 looser))).1.excludes = true ∧ (rowsOf 2 looser).all (·.holds [2, 1]) = true := by decide +kernel

/-- **With one side open the whole is open**, for each reason and on each side. -/
theorem open_side {n j k : Nat} {gs : List Con} (h : j < n) (w : Stop) :
    (∀ T : Reply n (below n j k gs), (join (k := k) (gs := gs) h T (.stopped w)).excludes = false) ∧
    ∀ U : Reply n (above n j k gs), (join (k := k) (gs := gs) h (.stopped w) U).excludes = false :=
  ⟨fun T => by cases T <;> rfl, fun U => by cases U <;> rfl⟩

/-- **A point needs one side**, whatever became of the other: it satisfies the rows of the parent. -/
theorem point_wins {n j k : Nat} {gs : List Con} (h : j < n) {y : List Nat} (hl : y.length = n) (hy : Sol (above n j k gs) y) (w : Stop) :
    (join h (.stopped w) (.point y hl hy)).solves = true := rfl

/-- `A:4745`, where step M30 stops although there is a solution. Here it comes from one side, and so there is a result. -/
theorem solvable_found :
    stop? (seek { splits := 0 } .nil (query 3 M30Tests.solvable)).1 = some (.splits .closed) ∧
    (seek {} .nil (query 3 M30Tests.solvable)).1.solves = true ∧ ∃ v, Total v ∧ Derives .nil (query 3 M30Tests.solvable) v :=
  ⟨by decide +kernel, by decide +kernel, seek_result (lim := {}) (by decide +kernel) (by decide +kernel)⟩

/-- **The simplex steps are one budget for the whole tree.** 19 are enough for the example. -/
theorem budgets :
    stop? (seek { pivots := 18 } .nil (query 2 stalled)).1 = some (.finder .pivots) ∧
    (seek { pivots := 19 } .nil (query 2 stalled)).2 = ⟨1, 19⟩ ∧ (seek { pivots := 19 } .nil (query 2 stalled)).1.excludes = true := by decide +kernel

/-! ## An unknown without an upper bound -/

/-- `stalled` with `p - q` for `b`. Now `p` and `q` can grow together for ever. -/
def drifting : Guards := [([-3, -4, 4], 8), ([3, 2, -2], -7), ([-5, 3, -3], 2)]

/-- **A split isn't step M25's box.** One split of `a` settles this, at `a ≤ 1`. Each side has infinitely many numbers left, and no certificate by a finite box
exists, for any sums and any amount of work. -/
def driftTree : Tree :=
  .split 0 1
    (.leaf ⟨[⟨.sum [(3, .row 0), (4, .row 2), (29, .row 3)], ([0, 0, 0], 3)⟩], .line 0⟩)
    (.leaf ⟨[⟨.sum [(1, .row 1), (3, .row 3)], ([0, 2, -2], -1)⟩, ⟨.div 2 (.line 0), ([0, 1, -1], 0)⟩,
      ⟨.sum [(1, .row 0), (1, .row 1)], ([0, -2, 2], 1)⟩, ⟨.div 2 (.line 2), ([0, -1, 1], 1)⟩,
      ⟨.sum [(1, .line 1), (1, .line 3)], ([0, 0, 0], 1)⟩], .line 4⟩)

theorem drifting_excl : Excl .nil (query 3 drifting) := guards_excl (T := driftTree) (by decide +kernel)

theorem drifting_no_box (cut : Bool) (lss : List (List Int)) (work : Nat) : ∃ why, M25Box.judge cut 3 (rowsOf 3 drifting) lss work = .refused why :=
  M25Box.unbounded_blocks (d := 2) (z := [3, 2, 0]) (r := [0, 1, 1]) (i := 1) (by decide) rfl
    (of_decide_eq_true (by decide +kernel)) (of_decide_eq_true (by decide +kernel)) (by decide) (by decide) lss work

/-- **The finder doesn't have this tree.** Its corners have fractions in `p`, and it splits `p` again and again, which never ends. So a stop after many
splits isn't evidence either. -/
theorem drifts :
    stop? (seek { splits := 5 } .nil (query 3 drifting)).1 = some (.splits .closed) ∧ (seek { splits := 5 } .nil (query 3 drifting)).2.splits = 5 := by
  decide +kernel

/-! ## One value of a request -/

/-- `3a + 4b ≥ 8v`, `3a + 2b ≤ 7v` and `3b + 2v ≤ 5a`, and the result is `v`. -/
def scaled : Guards := [([8, -3, -4], 0), ([-7, 3, 2], 0), ([2, -5, 3], 0)]

/-- **An exclusion is about the value that was asked for.** The result can't be 1. It can be 2, and the tree for 1 is refused there. -/
theorem scaled_values :
    ¬ Derives .nil (query 3 scaled) (.ofNat 1) ∧ (seekValue { splits := 0 } .nil (query 3 scaled) (.ofNat 1)).1.excludes = false ∧
    (seekValue {} .nil (query 3 scaled) (.ofNat 2)).1.solves = true ∧
    ((tree? (seekValue {} .nil (query 3 scaled) (.ofNat 1)).1).elim false fun T => (checkValue .nil (query 3 scaled) (.ofNat 2) T).isSome) = true :=
  ⟨seekValue_excl (lim := {}) (by decide +kernel) (Total.ofNat 1), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## From the measurement -/

/-- The generated system `I:8375`: `2a ≤ 2b + 5`, and `3a + 5b = 9`. The kernel runs the finder. `scripts/m34/Replay.lean` has the kernel check the trees of
all ten requests that step M30 leaves open and this finder excludes. -/
def nested : Guards := [([2, -2], -5), ([-3, -5], 9), ([3, 5], -9)]

/-- **One split isn't enough** for the finder here, and two are, one inside the other. -/
theorem nested_excl :
    (seek { splits := 1 } .nil (query 2 nested)).1.excludes = false ∧ Excl .nil (query 2 nested) ∧
    ((tree? (seek {} .nil (query 2 nested)).1).map fun T => (T.size.splits, T.size.depth)) = some (2, 2) :=
  ⟨by decide +kernel, seek_excl (lim := {}) (by decide +kernel), by decide +kernel⟩

/-- `E:8912` with its last guard one looser, **the only request of the measurement without a solution that stays open here**. -/
def last : Guards :=
  [([0, 0, -2, 2, -1], 3), ([-2, -1, 1, 0, -1], 1), ([2, -2, 1, 1, 1], -1), ([0, 0, -1, 0, -2], -3), ([1, -2, 2, 2, -2], -2), ([-2, 2, 2, -2, 1], -4)]

/-- It has a derivation without a split. The numbers are called `a` to `e`: the lines 2, 0 and 3 say `c ≤ 1`, `c ≥ 1 + 3d` and `e ≥ 1`, and with them two
guards say `b ≤ a` and `b > a`. -/
theorem last_excl : Excl .nil (query 5 last) :=
  M23Round.guards_excl (D := ⟨[
    ⟨.sum [(1, .row 2), (1, .row 5), (2, .row 0)], ([0, 0, -1, 3, 0], 1)⟩,
    ⟨.sum [(3, .row 2), (3, .row 5), (1, .line 0), (6, .unknown 4)], ([0, 0, 8, 0, 0], -14)⟩,
    ⟨.div 8 (.line 1), ([0, 0, 1, 0, 0], -1)⟩,
    ⟨.sum [(1, .row 0), (2, .line 2), (2, .unknown 3)], ([0, 0, 0, 0, -1], 1)⟩,
    ⟨.sum [(1, .row 5), (2, .line 0), (4, .unknown 3), (1, .line 3)], ([-2, 2, 0, 0, 0], -1)⟩,
    ⟨.div 2 (.line 4), ([-1, 1, 0, 0, 0], 0)⟩,
    ⟨.sum [(1, .row 2), (1, .line 0), (4, .unknown 3), (1, .line 3)], ([2, -2, 0, 0, 0], 1)⟩,
    ⟨.div 2 (.line 6), ([1, -1, 0, 0, 0], 1)⟩,
    ⟨.sum [(1, .line 5), (1, .line 7)], ([0, 0, 0, 0, 0], 1)⟩], .line 8⟩) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M34Split.sides_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Split.sides_iff
/--
info: 'Cleap.Bridge.M34Split.check_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Split.check_sound
/--
info: 'Cleap.Bridge.M34Split.guards_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Split.guards_excl
/--
info: 'Cleap.Bridge.M34Split.value_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Split.value_excl
/--
info: 'Cleap.Bridge.M34Find.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Find.seek_excl
/--
info: 'Cleap.Bridge.M34Find.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Find.seekValue_excl
/--
info: 'Cleap.Bridge.M34Find.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Find.seek_result
/--
info: 'Cleap.Bridge.M34Find.join_excludes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M34Find.join_excludes
/--
info: 'Cleap.Bridge.M34Tests.stalled_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stalled_excl
/--
info: 'Cleap.Bridge.M34Tests.missing_number' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms missing_number
/--
info: 'Cleap.Bridge.M34Tests.drifting_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms drifting_excl
/--
info: 'Cleap.Bridge.M34Tests.drifting_no_box' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms drifting_no_box
/--
info: 'Cleap.Bridge.M34Tests.nested_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms nested_excl
/--
info: 'Cleap.Bridge.M34Tests.last_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms last_excl

end Cleap.Bridge.M34Tests
