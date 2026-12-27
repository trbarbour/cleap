import Cleap.Bridge.REP115Rules
import Cleap.Tests.REP101Client
import Cleap.Tests.REP115Queries

/-!
# Cleap.Tests.REP115Client: counts for queries that draw an unknown in one branch (step REP115)

doc/TASK-LEAN-AFTER-1033.md, "REP115"; `Cleap/Bridge/REP115Local.lean`, `Cleap/Bridge/REP115Rules.lean`;
doc/reports/REPORT-REP115.md. The queries are in `Cleap/Tests/REP115Queries.lean`, with one of step REP101.
This module imports them.

1. `oneSide` and `deeper`: a label of an unknown really moves. The agreement by rules, the bijection, the world and the counts.
2. **The controls**: the names that an observer sees, the world with the labels of the text, one without the local unknown, one in
   another order, and a program with the labels of the text.
3. The first construct where step REP76's proof stops.
4. The judgement of step REP96 for such a query, also without fuel.
-/

namespace Cleap.Tests.REP115Client

open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP51 (World bitTy)
open Cleap.REP69 (Count count)
open Cleap.REP76 (Follows Sim ofTm reads ways nodes isTest)
open Cleap.REP77 (Fault)
open Cleap.REP91 (refer joined)
open Cleap.REP96 (Known judge)
open Cleap.REP101 (LateFollows textOf)
open Cleap.REP115
open Cleap.Tests.REP101Client (insideS inside_follows trace)
open Cleap.Tests.REP101Queries
open Cleap.Tests.REP115Queries
open KicsLean (Program Supply NonDet DecisionMap)

abbrev oneS := textOf (source% oneSide)
abbrev deepS := textOf (source% deeper)

/-! ## The agreement, by the rules -/

theorem one_follows : LateFollows oneSide.L oneS := follows_of_sim rfl fun n s =>
  .bind (.free 0) <| .bind (.free 1) <|
    .test (isTest oneSide.M1.G) (.var _ _ rfl)
      (.post (.eq (.lit false) (.var _ _ rfl)) (.lit true))
      (.bind (.free 3) <| .test (isTest oneSide.M2.G) (.var _ _ rfl) (.lit false) (.lit true))

theorem deep_follows : LateFollows deeper.L deepS := follows_of_sim rfl fun n s =>
  .bind (.free 0) <| .test (isTest deeper.M1.G) (.var _ _ rfl) (.lit true)
    (.bind (.free 1) <| .test (isTest deeper.M2.G) (.var _ _ rfl)
      (.post (.eq (.lit true) (.lit false)) (.lit true))
      (.bind (.free 3) <| .test (isTest deeper.M3.G) (.var _ _ rfl) (.lit false) (.lit true)))

/-! ## The bijection and the world -/

/-- Where the generator puts the labels 0, 1, … of the text. -/
def moved (o : Option (Raw 0)) : List Nat := o.elim [] fun r => (List.range r.given.size).map r.given.move.to
/-- The labels of the unknowns in the text. -/
def unknowns (o : Option (Raw 0)) : List Nat := o.elim [] fun r => r.given.label.draws.map Prod.fst

/-- A list of unknown bits. -/
def bitsAt (l : List Nat) : World := l.map fun k => ([k], bitTy)

/-- **The label of an unknown changes**: 2 and 3 are exchanged, and 2 is an unknown in the text. The generator gives 2 to the
equality of the other branch. Neither text is in the common fragment of step REP101. -/
theorem labels : moved oneS = [0, 1, 3, 2] ∧ unknowns oneS = [0, 1, 2] ∧ lateWorldOf oneS = bitsAt [0, 1, 3] ∧
    moved deepS = [0, 1, 3, 2] ∧ unknowns deepS = [0, 1, 2] ∧ lateWorldOf deepS = bitsAt [0, 1, 3] ∧
    (joined oneS).isNone ∧ (joined deepS).isNone := by decide +kernel

/-! ## The counts -/

/-- What the client says: `exact` with the counts of `true` and `false`, or why it refuses. -/
inductive Said
  | counted (exact : Bool) (yes no : Nat)
  | refused (e : Refusal)
  deriving DecidableEq

def said (q : Program Own) (o : Option (Raw 0)) (W : World) (n budget : Nat) : Said :=
  match countLate q o W n budget with
  | .ok c => .counted c.exact (c.low true) (c.low false)
  | .error e => .refused e

/-- What the raw client of step REP69 says in a world that it is given. It checks nothing. -/
def raw (P : Program Ref) (W : World) : Bool × Nat × Nat :=
  let c := count W bit P 1 60
  (c.exact, c.low true, c.low false)

/-- The runs give these numbers. For `oneSide` with `x = false` there is one answer, and it counts for both values of `y`, which
that branch never draws. -/
theorem runs : said oneSide.L oneS (bitsAt [0, 1, 3]) 0 60 = .counted true 4 2 ∧
    said deeper.L deepS (bitsAt [0, 1, 3]) 0 60 = .counted true 5 1 ∧
    said oneSide.L oneS (bitsAt [0, 1, 3]) 0 3 = .counted false 0 0 ∧
    [oneS, deepS].map (fun o => (ways o true, ways o false, nodes o)) = [(4, 2, 15), (5, 1, 15)] := by decide +kernel

/-- **By the theorem**: whatever list is accepted, at every positive fuel and budget, an exact count is 4 and 2. -/
theorem one_exact {W : World} {n budget : Nat} {c : Count} (h : countLate oneSide.L oneS W n budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = if v then 4 else 2 :=
  (countLate_exact one_follows h he v).trans (by revert v; decide +kernel)

/-- **With no run at all**: from 15 nodes on the client accepts the generator's world and is exact. -/
theorem one_always (n : Nat) {budget : Nat} (hb : 15 ≤ budget) :
    ∃ c, countLate oneSide.L oneS (bitsAt [0, 1, 3]) n budget = .ok c ∧ ∀ v, c.low v = if v then 4 else 2 := by
  obtain ⟨c, hc, he⟩ := countLate_enough one_follows rfl n (Nat.le_trans (by decide +kernel) hb)
  rw [labels.2.2.1] at hc
  exact ⟨c, hc, one_exact hc he⟩

/-- **`inside` of step REP101**, which draws in both branches. REP101 had to put its unknowns in front by hand. -/
theorem inside_exact {W : World} {n budget : Nat} {c : Count} (h : countLate inside.L insideS W n budget = .ok c)
    (he : c.exact = true) (v : Bool) : c.low v = if v then 6 else 2 :=
  (countLate_exact inside_follows h he v).trans (by revert v; decide +kernel)

/-! ## The controls -/

/-- The text as a program with its own labels. -/
def old (o : Option (Raw 0)) : Program Ref := (o.getD .free).given.run

/-- **An observer who keeps the names can tell the two orders apart.** The maps of the answers are the text's, moved. -/
theorem traces : trace (refer oneSide.L) ≠ trace (old oneS) ∧ trace (refer deeper.L) ≠ trace (old deepS) ∧
    trace (refer oneSide.L) = (trace (old oneS)).map (Cleap.REP97.mvM (place (oneS.getD .free).given).to) := by decide +kernel

/-- **Swapped labels.** In the world with the text's labels the raw client is wrong and says exact: 6 and 4, where 4 and 2 are
right. The same happens with the text's program in the generator's world. If both have the text's labels, it is right. -/
theorem swapped : raw (refer oneSide.L) (bitsAt [0, 1, 2]) = (true, 6, 4) ∧ raw (old oneS) (bitsAt [0, 1, 3]) = (true, 6, 4) ∧
    raw (old oneS) (bitsAt [0, 1, 2]) = (true, 4, 2) ∧
    said oneSide.L oneS (bitsAt [0, 1, 2]) 0 60 = .refused (.world (.missing [3] bitTy)) := by decide +kernel

/-- **The unused alternative.** Without `y` in the world the branch that doesn't draw it counts once instead of twice, and the raw
client says 3 and 2, exact. The check refuses that list, and also the right names in another order. -/
theorem unused : raw (refer oneSide.L) (bitsAt [0, 1]) = (true, 3, 2) ∧
    said oneSide.L oneS (bitsAt [0, 1]) 0 60 = .refused (.world (.missing [3] bitTy)) ∧
    said oneSide.L oneS (bitsAt [0, 3, 1]) 0 60 = .refused (.world .order) := by decide +kernel

/-- **By the theorem** the wrong world has no setting, so no proof can give it one. -/
theorem no_wrong_setting : ¬ Cleap.REP96.Setting (bitsAt [0, 1, 2]) bit (lateRefined one_follows) (ways oneS) :=
  Cleap.REP108.no_setting (n := 1) (budget := 60) (v := true) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The first gap -/

/-- **Where REP76's proof stops**: at the unknown in the branch for `true`. The rule for a match gives it the number 2, before the
equality of the other branch, and the program has 3 there. All that comes before fits. -/
theorem first_gap {s : Supply} (env : Fin 2 → Ref) : ¬ Sim 1 s (NonDet.hole (Supply.idAt 3 s)) .free env 2 3 ∧
    LateSim 1 s (NonDet.hole (Supply.idAt 3 s)) .free env 3 4 := by
  refine ⟨fun h => ?_, .free 3⟩
  have h : KicsLean.Bool.L.hole (.prog (2 :: s)) = .hole (.prog (3 :: s)) := congrArg Prod.fst h
  have := (List.cons.inj (KicsLean.ID.prog.inj (KicsLean.Bool.L.hole.inj h))).1
  exact absurd this (by decide)

/--
error: agreement%: the text has an unknown with the number 2 here:
  Raw.free
and the generated program has
  NonDet.hole (Supply.idAt 3 s)
-/
#guard_msgs in
example : Follows oneSide.L oneS := agreement% oneSide for oneS

/-- So the query doesn't follow its text in the sense of step REP76, whatever the proof. -/
theorem not_old : ¬ Follows oneSide.L oneS := fun ⟨r, e, h⟩ => by
  cases e
  have : trace (refer oneSide.L) = trace (old oneS) := by
    unfold trace KicsLean.searchAt; rw [show refer oneSide.L 1 .root = _ from h 1 .root]; rfl
  exact traces.1 this

/-! ## The judgement -/

/-- **All that builds on step REP96's setting applies**, at fuel 0 too: there the match on `x` is cut, and the judgement says that
0 and 0 are the counts of the term only. -/
theorem judged : let j := judge (late_setting one_follows rfl)
    ((j 0 60).known, (j 0 60).low true, (j 0 60).low false) = (.explored, 0, 0) ∧
    ((j 1 60).known, (j 1 60).low true, (j 1 60).low false) = (.justified, 4, 2) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP115.labels_setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms labels_setting
/-- info: 'Cleap.REP115.count_moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_moved
/-- info: 'Cleap.REP115.late_setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms late_setting
/-- info: 'Cleap.REP115.countLate_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countLate_exact
/-- info: 'Cleap.REP115.countLate_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countLate_enough
/-- info: 'Cleap.REP115.countLate_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countLate_common
/-- info: 'Cleap.Tests.REP115Client.one_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_follows
/-- info: 'Cleap.Tests.REP115Client.one_always' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_always

end Cleap.Tests.REP115Client
