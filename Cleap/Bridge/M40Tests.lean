import Cleap.Bridge.M26Tests
import Cleap.Bridge.M34Tests
import Cleap.Bridge.M40Point

/-!
# Cleap.Bridge.M40Tests: results by splitting, without exporting a split (step M40)

doc/TASK-LEAN-AFTER-625.md M40; doc/reports/REPORT-M40.md. The kernel runs the searches and the checks here. `scripts/m40` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M34Tests (rowsOf stalled drifting last)
open Cleap.Bridge.M40Point

namespace Cleap.Bridge.M40Tests

def sides : List Nat := M21Point.sides

/-- What a test reads off an outcome: the numbers that the term accepts in the order of the rows, the refusal, or whether a budget was used up. -/
inductive Shown where
  | result (value : Option Nat) (y : List Nat)
  | refused (y : List Nat) (why : M26Answer.Refusal)
  | open (spent : Bool)
  deriving DecidableEq, Repr

def shown (p : Proposer) (n : Nat) (s : Guards) : Shown :=
  match recoverAny p .nil (query n s) with
  | .found x => .result x.value.num? x.member.unknowns.reverse
  | .refused y why => .refused y why
  | .open spent => .open spent

/-! ## Zero, one and up to twenty splits -/

/-- `A:4745`, where step M30 stops although there is a result. -/
abbrev solvable : Guards := M30Tests.solvable

/-- **No split is enough for nothing, one split finds a result**, and more change nothing. The simplex method alone needs two splits. -/
theorem by_splits :
    shown (splits { splits := 0 }) 3 solvable = .open true ∧ shown (splits { splits := 1 }) 3 solvable = .result (some 6) [6, 4, 0] ∧
    shown (splits {}) 3 solvable = .result (some 6) [6, 4, 0] ∧ shown (dive 1 2000) 3 solvable = .open true ∧
    shown (dive 2 2000) 3 solvable = .result (some 6) [6, 3, 0] := by decide +kernel

theorem solvable_result : ∃ v, Total v ∧ Derives .nil (query 3 solvable) v := recoverAny_sound (p := splits { splits := 1 }) (by decide +kernel)

/-- **The search without splits finds it as well**, with 12 numbers tried. One number for each of the 9 simplex steps after step M30's stop isn't enough;
two are. The boxes get no more than that (`matched`). -/
theorem without_splits :
    shown (boxes sides 11) 3 solvable = .open true ∧ shown (boxes sides 12) 3 solvable = .result (some 6) [6, 3, 0] ∧
    (splits { splits := 0 } 3 (rowsOf 3 solvable)).2 = ⟨0, 4, 0⟩ ∧ (splits { splits := 1 } 3 (rowsOf 3 solvable)).2 = ⟨1, 13, 0⟩ ∧
    (matched 1 sides (dive 2 2000) 3 (rowsOf 3 solvable)) = (.numbers [6, 3, 0], ⟨0, 0, 12⟩) := by decide +kernel

/-! ## Neither search replaces the other -/

/-- `J:2039`. The boxes need 30 numbers, and step M34 leaves it open with 20 splits. -/
def near : Guards := [([-3, 0, 3, 5], 6), ([5, -3, 1, 0], -3), ([0, -2, -4, 5], -8), ([-3, 1, 1, -2], -10), ([4, -3, 2, 3], -1), ([-4, 3, -2, -3], 1)]

/-- `L:3211`. One split finds a result. -/
def far : Guards := [([-3, 4, -1], 570), ([1, -2, 4], 561), ([0, -5, 4], 486), ([-3, -2, -4], -933)]

/-- **Each finds what the other doesn't.** The boxes up to 255 are gone through in fewer than 1,000 numbers, and hold no solution of `far`. -/
theorem neither :
    shown (boxes sides 30) 4 near = .result (some 4) [4, 6, 0, 1] ∧ shown (splits { splits := 5 }) 4 near = .open true ∧
    shown (dive 5 2000) 4 near = .open true ∧
    shown (splits { splits := 1 }) 3 far = .result (some 1693) [1693, 1127, 0] ∧ shown (boxes sides 1000) 3 far = .open false := by decide +kernel

/-! ## Numbers that hold only without a guard -/

/-- The search on the rows without one of them. -/
def without (i : Nat) (p : Proposer) : Proposer := fun n gs => p n (gs.eraseIdx i)

/-- **The term refuses numbers that leave out a guard, and names it.** The first request has a result, and its third guard isn't needed for the numbers found.
The second request has none, though any two of its guards have a solution. -/
theorem dropped :
    (List.range 3).map (fun i => shown (without i (dive 20 2000)) 3 solvable) =
      [.refused [0, 0, 0] (.guard 1), .refused [4, 0, 0] (.guard 2), .result (some 6) [6, 3, 0]] ∧
    (List.range 3).map (fun i => shown (without i (dive 20 2000)) 2 stalled) =
      [.refused [1, 1] (.guard 1), .refused [2, 1] (.guard 2), .refused [1, 2] (.guard 3)] := by decide +kernel

/-- Too few numbers, too many, and any others. -/
theorem other_numbers :
    shown (given [6, 3]) 3 solvable = .refused [6, 3] (.length 3 2) ∧ shown (given [6, 3, 0, 0]) 3 solvable = .refused [6, 3, 0, 0] (.length 3 4) ∧
    shown (given [3, 6, 0]) 3 solvable = .refused [3, 6, 0] (.guard 1) := by decide +kernel

/-! ## A request without a result -/

/-- **Nothing is found, whatever the search**: each function that hands over numbers is refused, or hands over none. -/
theorem infeasible (p : Proposer) : (recoverAny p .nil (query 2 stalled)).isFound = false := recoverAny_of_excl M34Tests.stalled_excl

/-- **The splits close both sides, and that doesn't leave this module as an exclusion.** "Open" is all that is said. Step M34 has a tree here. -/
theorem infeasible_open :
    shown (splits {}) 2 stalled = .open false ∧ shown (dive 20 2000) 2 stalled = .open false ∧
    (M34Find.seek {} .nil (query 2 stalled)).1.excludes = true := by decide +kernel

/-- `E:8912` with its last guard one looser. It has no result (`M34Tests.last_excl`), and the splits don't come to an end. -/
theorem infeasible_spent : shown (dive 5 2000) 5 last = .open true ∧ ∀ p : Proposer, (recoverAny p .nil (query 5 last)).isFound = false :=
  ⟨by decide +kernel, fun _ => recoverAny_of_excl M34Tests.last_excl⟩

/-! ## Budgets -/

/-- **A budget that is used up says nothing.** The request has a result, and each search stops before it: for want of a split, of a simplex step and of a
number. `drifting` has no result, and stops in the same way. -/
theorem budgets :
    shown (dive 1 2000) 3 solvable = .open true ∧ shown (dive 2 13) 3 solvable = .open true ∧ shown (dive 2 14) 3 solvable = .result (some 6) [6, 3, 0] ∧
    shown (splits { pivots := 12 }) 3 solvable = .open true ∧ shown (boxes sides 11) 3 solvable = .open true ∧
    shown (dive 5 2000) 3 drifting = .open true := by decide +kernel

/-- Two searches in turn: the second is asked only where the first has nothing, and the work is that of both. -/
theorem in_turn :
    orThen (boxes sides 12) (dive 20 2000) 3 (rowsOf 3 solvable) = (.numbers [6, 3, 0], ⟨0, 0, 12⟩) ∧
    orThen (boxes sides 5) (dive 20 2000) 3 (rowsOf 3 solvable) = (.numbers [6, 3, 0], ⟨2, 14, 5⟩) ∧
    (orThen (boxes sides 5) (dive 20 2000) 2 (rowsOf 2 stalled)).1 = .spent := by decide +kernel

/-! ## One value of a request -/

def valueShown (p : Proposer) (n : Nat) (s : Guards) (v : Nat) : Option (List Nat) ⊕ M21Point.Refusal :=
  match recoverValue p .nil (query n s) (.ofNat v) with
  | .found m => .inl (some m.unknowns.reverse)
  | .refused _ why => .inr why
  | .open _ => .inl none

/-- **Numbers for another value are refused**, although they satisfy every guard. -/
theorem one_value :
    valueShown (given [6, 3, 0]) 3 solvable 5 = .inr (.result (some 6)) ∧ valueShown (given [6, 3, 0]) 3 solvable 6 = .inl (some [6, 3, 0]) ∧
    valueShown (splits {}) 3 solvable 6 = .inl (some [6, 4, 0]) := by decide +kernel

/-! ## Outside the grammar -/

/-- `let a := free; a ≤ 2 &> failed` and `let a := free; a ≤ 2 &> (a ? a)`. **The rows alone don't make a result.** The numbers satisfy them, and the term
doesn't evaluate: the first has no result, and the second has one that isn't read here. -/
theorem outside :
    (match recoverAny (splits {}) .nil M26Tests.noResult with | .refused y why => some (y, why) | _ => none) = some ([0], .unread) ∧
    (match recoverAny (splits {}) .nil M26Tests.choice with | .refused y why => some (y, why) | _ => none) = some ([0], .unread) := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M40Point.recoverAny_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.recoverAny_sound
/--
info: 'Cleap.Bridge.M40Point.recoverValue_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.recoverValue_sound
/--
info: 'Cleap.Bridge.M40Point.recoverAny_of_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.recoverAny_of_excl
/--
info: 'Cleap.Bridge.M40Point.recoverAny_of_rows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.recoverAny_of_rows
/--
info: 'Cleap.Bridge.M40Point.recoverValue_of_rows' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.recoverValue_of_rows
/--
info: 'Cleap.Bridge.M40Point.splits_sol' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.splits_sol
/--
info: 'Cleap.Bridge.M40Point.boxes_sol' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.boxes_sol
/--
info: 'Cleap.Bridge.M40Point.splits_kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M40Point.splits_kept
/--
info: 'Cleap.Bridge.M40Point.matched_le' does not depend on any axioms
-/
#guard_msgs in
#print axioms M40Point.matched_le
/--
info: 'Cleap.Bridge.M40Tests.solvable_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms solvable_result
/--
info: 'Cleap.Bridge.M40Tests.neither' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms neither
/--
info: 'Cleap.Bridge.M40Tests.dropped' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms dropped
/--
info: 'Cleap.Bridge.M40Tests.infeasible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms infeasible
/--
info: 'Cleap.Bridge.M40Tests.infeasible_spent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms infeasible_spent

end Cleap.Bridge.M40Tests
