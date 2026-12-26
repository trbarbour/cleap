import Cleap.Bridge.REP40Calls
import Cleap.Tests.REP31Links

/-!
# Cleap.Tests.REP40Uses: a definition used once, twice, and under a wrong name (step REP40)

doc/TASK-LEAN-AFTER-692.md, "REP40"; `Cleap/Bridge/REP40Calls.lean`; doc/reports/REPORT-REP40.md.

1. Two calls, one call read twice, and two calls with one label.
2. Names and decisions: a call in a branch that isn't chosen.
3. Queries that `@[logic]` generated are translations of programs with calls.
4. A definition that uses another one, and naming schemes that fail.
-/

namespace Cleap.Tests.REP40Uses

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP40 Cleap.REP40.Call
open Cleap.Tests.REP28Guards Cleap.Tests.REP31Links
open KicsLean (searchAt Supply)

/-- `false <|> true`, as the generator orders it. -/
def coin : Src 0 := .or 0 ff tt
/-- `true <|> true <|> false`: `true` in two ways and `false` in one. -/
def loaded : Src 0 := .pick 0 true [true, false]

def ends (d : Src 0) (p : Call 0) (v : Bool) (budget : Nat := 60) : Nat × Nat :=
  let l := occurrences REP31.bit v (searchAt (p.run d) 1 budget).answers
  (shares (p.world d .root) l, l.length)

/-- The ways of the source, and (assignments, answers) of the search, for `true` and for `false`; then the nodes. -/
def seen (d : Src 0) (p : Call 0) (budget : Nat := 60) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × Nat :=
  ((p.ways d true, p.ways d false), ends d p true budget, ends d p false budget, (searchAt (p.run d) 1 budget).nodes)

/-- The entries of each answer, in the order they were made. -/
def paths (d : Src 0) (p : Call 0) : List (List (KicsLean.ID × KicsLean.Decision)) :=
  (searchAt (p.run d) 1 60).answers.map fun a => a.map.reverse

/-! ## Two calls, one call, and one label for two -/

/-- **Two calls draw twice.** Two coins differ in two of four ways, two loaded draws in four of nine. -/
theorem independent : Fresh coin (twice 0 1 differ) ∧ Fresh loaded (twice 0 1 differ) ∧
    seen coin (twice 0 1 differ) = ((2, 2), (2, 2), (2, 2), 7) ∧
    seen loaded (twice 0 1 differ) = ((4, 5), (4, 4), (5, 5), 13) := by decide +kernel

/-- **One call read twice draws once**, so it never differs from itself. -/
theorem shared : Fresh coin (once 0 differ) ∧ seen coin (once 0 differ) = ((0, 2), (0, 0), (2, 2), 3) ∧
    seen loaded (once 0 differ) = ((0, 3), (0, 0), (3, 3), 4) := by decide +kernel

/-- **Two calls with one label.** The source still means two draws and gives `true` in two ways, or four. The search is that of
one call and finds none. The check on the source refuses the program. -/
theorem reused : ¬ Fresh coin (twice 0 0 differ) ∧
    (twice 0 0 differ).ways coin true = 2 ∧ (twice 0 0 differ).ways loaded true = 4 ∧
    ends coin (twice 0 0 differ) true = (0, 0) ∧ ends loaded (twice 0 0 differ) true = (0, 0) ∧
    paths loaded (twice 0 0 differ) = paths loaded (once 0 differ) := by decide +kernel

/-- **By the theorems**, for both values: the count of two loaded draws. -/
theorem loaded_count (v : Bool) : (twice 0 1 differ).ways loaded v = (ends loaded (twice 0 1 differ) v).1 :=
  Call.count_ways (by decide) (by decide +kernel) (by decide +kernel) v

/-- `let x := f; let y := f; (x =:= y) &> x`. -/
def agree : Call 0 := twice 0 1 (.post (.eq 2 (.var 1) (.var 0)) (.var 1))

/-- A guard between two calls: `2 · 2` ways to `true` and `1 · 1` to `false` for the loaded draw, `1` and `1` for a coin. -/
theorem guarded : seen loaded agree = ((4, 1), (4, 4), (1, 1), 13) ∧ seen coin agree = ((1, 1), (1, 1), (1, 1), 7) := by
  decide +kernel

/-! ## Names and decisions -/

/-- `let b := free; match b with | true => f | false => f`, with the two calls at 1 and 2. -/
def branches (c c' : Nat) : Call 0 := .bind (.free 0) (.test (.var 0) (.call c) (.call c'))

/-- **Three names, two decisions on each path.** The world has the bit and one draw for each call. An answer has an entry for
the call of its own branch and none for the other, so it stands for both ways to draw there. -/
theorem unchosen : Fresh coin (branches 1 2) ∧
    (branches 1 2).world coin .root = [(.prog [0], 2), (.prog [0, 1], 2), (.prog [0, 2], 2)] ∧
    (paths coin (branches 1 2)).map (List.map Prod.fst) =
      [[.prog [0], .prog [0, 2]], [.prog [0], .prog [0, 2]], [.prog [0], .prog [0, 1]], [.prog [0], .prog [0, 1]]] ∧
    seen coin (branches 1 2) = ((4, 4), (4, 2), (4, 2), 7) := by decide +kernel

/-- **A branch that can't be chosen** has a name too, and no path decides it. By `unchosen_ways` every way counts twice. -/
theorem dead : (Call.test (.lit true) (.lit true) (.call 1) : Call 0).world coin .root = [(.prog [0, 1], 2)] ∧
    paths coin (.test (.lit true) (.lit true) (.call 1)) = [[]] ∧
    seen coin (.test (.lit true) (.lit true) (.call 1)) = ((2, 0), (2, 1), (0, 0), 1) := by decide +kernel

/-- **One label in two branches that exclude each other.** No path meets both calls, so the four answers have the right values.
But the names are listed twice, and the paths can't be weighed: each answer now stands for one assignment instead of two. -/
theorem exclusive : ¬ Fresh coin (branches 1 1) ∧ (branches 1 1).ways coin true = 4 ∧
    ends coin (branches 1 1) true = (2, 2) ∧ ends coin (branches 1 1) false = (2, 2) := by decide +kernel

/-! ## Generated queries -/

@[logic] def flip : Bool := false <|> true
/-- Two calls. -/
@[logic] def flips : Bool :=
  let x := flip; let y := flip
  match x with | true => (match y with | true => false | false => true) | false => y
/-- One call, read twice. -/
@[logic] def flipOnce : Bool :=
  let x := flip
  match x with | true => (match x with | true => false | false => true) | false => x
/-- A call in each branch. -/
@[logic] def flipBranch : Bool := let b : Bool := free; match b with | true => flip | false => flip

def flipsC : Call 0 := twice 0 1 (.test (.var 1) (.test (.var 0) (.lit false) (.lit true)) (.var 0))
/-- Where `x` was read, the generator has already replaced it by its value. -/
def flipOnceC : Call 0 := .bind (.call 0) (.test (.var 0) (.test (.lit true) (.lit false) (.lit true)) (.lit false))

theorem flip_ref (n : Nat) (s : Supply) (c : Nat) :
    (flip.L n (Supply.site c s)).toRef = coin.lift (.at (c :: s)) n nobody := choose_ref n 0 (c :: s) nobody

/-- **Three generated queries are translations of programs with calls**, at every fuel and supply. So the generator names a
call's draws as `Call.lift` does. (In the last one it gives the first place to the branch for `false`.) This says nothing about other queries. -/
theorem generated (n : Nat) (s : Supply) :
    (flips.L n s).toRef = flipsC.lift coin s n nobody ∧
    (flipOnce.L n s).toRef = flipOnceC.lift coin s n nobody ∧
    (flipBranch.L n s).toRef = (branches 2 1).lift coin s n nobody := by
  refine ⟨?_, ?_, ?_⟩
  · refine ((isTest flips.M1.G) n _ _ _).trans ?_
    rw [isTest flips.M2.G, flip_ref, flip_ref]; rfl
  · refine ((isTest flipOnce.M1.G) n _ _ _).trans ?_
    rw [isTest flipOnce.M2.G, flip_ref]; rfl
  · refine ((isTest flipBranch.M1.G) n _ _ _).trans ?_
    rw [flip_ref, flip_ref]; rfl

/-! ## Other naming schemes -/

/-- `let x := free; let y := f; x differs from y`, where the unknown and the call have the same label. -/
def sameLabel : Call 0 := .bind (.free 1) (.bind (.call 1) differ)

/-- **A draw and a call may have one label**: `[1]` and `[0, 1]` are different names. -/
theorem draw_and_call : Fresh coin sameLabel ∧ sameLabel.world coin .root = [(.prog [1], 2), (.prog [0, 1], 2)] ∧
    seen coin sameLabel = ((2, 2), (2, 2), (2, 2), 7) := by decide +kernel

/-- **The definition's own labels, without the place of the call**: copying the text gives every copy the same names. -/
theorem pasted : ¬ Src.Fresh (.bind coin (.bind (coin.place id nobody) (.test (.var 1) (.var 0) tt)) : Src 0) ∧
    ((twice 0 1 differ).expand 1 coin).Fresh := by decide +kernel

/-- **Room for the labels.** The definition's label 1 with a numbering for labels below 1 meets the label 0 of the next call. -/
theorem no_room : ¬ ((twice 0 1 differ).expand 1 (.bind (.or 0 ff tt) (.or 1 ff tt))).Fresh ∧
    ((twice 0 1 differ).expand 2 (.bind (.or 0 ff tt) (.or 1 ff tt))).Fresh := by decide +kernel

/-- **A definition with a label used twice** isn't repaired by the calls: each call inherits the mistake. -/
theorem bad_definition : ¬ Fresh REP31Links.reused (.call 0 : Call 0) ∧ (Call.call 0 : Call 0).ways REP31Links.reused true = 2 ∧
    ends REP31Links.reused (.call 0) true = (0, 0) := by decide +kernel

/-- **A definition that calls another one**: write out the inner calls first. `two` differs from itself in no way, and two calls
of `two` in eight of sixteen. Four calls of the coin have four names. -/
def two : Src 0 := (twice 0 1 differ).expand 1 coin

theorem nested : two.Fresh ∧ Fresh two (twice 0 1 differ) ∧ ((twice 0 1 differ).world two .root).length = 4 ∧
    seen two (once 0 differ) = ((0, 4), (0, 0), (4, 4), 7) ∧
    seen two (twice 0 1 differ) = ((8, 8), (8, 8), (8, 8), 31) := by decide +kernel

/-- **What recursion would do.** `rec n` calls the definition at one place, `n` levels deep, as fuel unfolds it. If each level
passes on the supply of its call, the names are new at each level, and their number grows with `n`. If each level started from
the same supply, there would be one name for all levels. -/
def levels (step : Supply → Supply) : Nat → Supply → List KicsLean.ID
  | 0, _ => []
  | n + 1, s => (Names.at s).id 0 :: levels step n (step s)

theorem recursion : (levels (1 :: ·) 4 .root).Nodup ∧ (levels (1 :: ·) 4 .root).length = 4 ∧
    levels (1 :: ·) 3 .root = [.prog [0], .prog [0, 1], .prog [0, 1, 1]] ∧ ¬ (levels id 2 .root).Nodup := by decide +kernel

/-! ## The premises that are left -/

/-- A definition that returns an unread bit: its calls aren't read, and the count is refused. -/
theorem unread : (Call.call 0 : Call 0).settled openS = false ∧ (twice 0 1 differ).settled openS = true ∧
    seen openS (twice 0 1 differ) = ((2, 2), (2, 2), (2, 2), 7) := by decide +kernel

/-- Too few nodes: `budgetCut` tells, and ways are missing. -/
theorem too_few : (searchAt ((twice 0 1 differ).run coin) 1 6).flags.budgetCut = true ∧
    ends coin (twice 0 1 differ) false 6 = (1, 1) ∧ (twice 0 1 differ).ways coin false = 2 ∧
    (searchAt ((twice 0 1 differ).run coin) 1 7).flags.budgetCut = false := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP40.calls_apart' does not depend on any axioms -/
#guard_msgs in #print axioms calls_apart
/-- info: 'Cleap.REP40.Call.lift_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_expand
/-- info: 'Cleap.REP40.Call.outcomes_expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outcomes_expand
/-- info: 'Cleap.REP40.Call.expand_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms expand_fresh
/-- info: 'Cleap.REP40.Call.world_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Call.world_nodup
/-- info: 'Cleap.REP40.Call.lift_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Call.lift_linked
/-- info: 'Cleap.REP40.Call.count_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Call.count_ways
/-- info: 'Cleap.REP40.Call.twice_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twice_differ
/-- info: 'Cleap.REP40.Call.reuse_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reuse_differ
/-- info: 'Cleap.REP40.Call.unchosen_ways' depends on axioms: [propext] -/
#guard_msgs in #print axioms unchosen_ways
/-- info: 'Cleap.Tests.REP40Uses.generated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms generated

end Cleap.Tests.REP40Uses
