import Cleap.Bridge.REP85Count
import Cleap.Tests.REP31Links
import Cleap.Tests.REP85Queries

/-!
# Cleap.Tests.REP85Client: counts for queries with the generator's labels (step REP85)

doc/TASK-LEAN-AFTER-928.md, "REP85"; `Cleap/Bridge/REP85Order.lean`, `Cleap/Bridge/REP85Count.lean`;
doc/reports/REPORT-REP85.md. The queries are in `Cleap/Tests/REP85Queries.lean`.

1. For each query a source text, and the proof that the generated program is its translation with the generator's labels. The
   translation with the labels in the order of the text is a different program.
2. The counts at every place, positive fuel and budget from a bound on, with a world written by hand.
3. The bijection for each text, and its action on a search that was cut.
4. What fails: equality of the traces if the names are observed, the world of the other order, and a bijection that leaves out
   one of the two exchanges.
-/

namespace Cleap.Tests.REP85Client

open Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP67 Cleap.REP85
open Cleap.Tests.REP31Links Cleap.Tests.REP85Queries
open KicsLean (ID DecisionMap Program Supply searchAt)

/-! ## The sources -/

def yes {Γ : Nat} : Raw Γ := .lit true
def no {Γ : Nat} : Raw Γ := .lit false
def coin {Γ : Nat} : Raw Γ := .or no yes

def bothR : Raw 0 := .bind .free (.test (.var 0) (.bind .free coin) (.or yes yes))
def nestedR : Raw 0 := .bind .free (.test (.post (.eq (.eq (.var 0) .free) yes) (.var 0)) yes no)
def aliasedR : Raw 0 := .bind .free (.bind .free (.test (.var 1) (.test (.post (.eq (.var 0) .free) (.var 0)) no yes) coin))
def belowR : Raw 0 := .bind (.or coin .free) (.test (.var 0) yes no)

/-! ## The generated programs -/

abbrev Agree (q : Program Bool.L) (r : Raw 0) : Prop := Late Bool.L.refIso q r

theorem choice_ref (i : ID) (f g : Unit → Bool.L) :
    (choice2 i f g).toRef = .choice i [0, 0] fun | 0 => (f ()).toRef | 1 => (g ()).toRef | _ => .fail :=
  congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl)

theorem both_agrees : Agree bothDraw.L bothR := fun n s => by
  refine ((isTest bothDraw.M1.G) n _ _ _).trans ?_
  rw [choice_ref, choice_ref]; rfl

theorem nested_agrees : Agree nestedEq.L nestedR := fun n s => by
  refine ((isTest nestedEq.M1.G) n _ _ _).trans ?_
  rw [ensure_ref, Bool.L.toRef_ofRef]
  show REP31.test _ _ n (KicsLean.ensure.L n (KicsLean.unify _ (Bool.L.toRef (Bool.L.ofRef _)) _) _) = _
  rw [Bool.L.toRef_ofRef]; rfl

theorem aliased_agrees : Agree aliased.L aliasedR := fun n s => by
  refine ((isTest aliased.M1.G) n _ _ _).trans ?_
  rw [choice_ref, isTest aliased.M2.G, ensure_ref, Bool.L.toRef_ofRef]; rfl

theorem below_agrees : Agree below.L belowR := fun n s => by
  refine ((isTest below.M1.G) n _ _ _).trans ?_
  rw [choice_ref, choice_ref]; rfl

/-! ## The counts, without a run -/

/-- A world of bits at the given places, written by hand. -/
def bitsAt (l : List Nat) (s : Supply) : World := l.map fun k => (Supply.idAt k s, 2)

abbrev counted (W : Supply → World) (q : Program Bool.L) (s : Supply) (n budget : Nat) (v : Bool) : Nat :=
  total Bool.L.refIso (W s) (started q s) n budget v

/-- **Both branches draw.** Of the sixteen ways, those with `x = false` give `true`, and the others give each value in half. -/
theorem both_count (s : Supply) (n : Nat) {budget : Nat} (hb : 31 ≤ budget) (v : Bool) :
    counted (bitsAt [0, 2, 3, 1]) bothDraw.L s (n + 1) budget v = if v then 12 else 4 :=
  (both_agrees.count rfl s n hb v).trans (by revert v; decide +kernel)

/-- **The nested equality**: its draw has the label 1, before the inner operator's 2 and the outer operator's 3. -/
theorem nested_count (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted (bitsAt [0, 1]) nestedEq.L s (n + 1) budget v = 1 :=
  (nested_agrees.count rfl s n hb v).trans (by revert v; decide +kernel)

theorem aliased_count (s : Supply) (n : Nat) {budget : Nat} (hb : 31 ≤ budget) (v : Bool) :
    counted (bitsAt [0, 1, 3, 2]) aliased.L s (n + 1) budget v = 6 :=
  (aliased_agrees.count rfl s n hb v).trans (by revert v; decide +kernel)

theorem below_count (s : Supply) (n : Nat) {budget : Nat} (hb : 15 ≤ budget) (v : Bool) :
    counted (bitsAt [2, 0, 1]) below.L s (n + 1) budget v = 4 :=
  (below_agrees.count rfl s n hb v).trans (by revert v; decide +kernel)

/-- **A check from outside**: the runs, computed at one place, give these numbers. Nothing above uses this. -/
theorem runs : (∀ v, counted (bitsAt [0, 2, 3, 1]) bothDraw.L .root 1 31 v = if v then 12 else 4) ∧
    (∀ v, counted (bitsAt [0, 1]) nestedEq.L .root 1 7 v = 1) ∧
    (∀ v, counted (bitsAt [0, 1, 3, 2]) aliased.L .root 1 31 v = 6) ∧
    (∀ v, counted (bitsAt [2, 0, 1]) below.L .root 1 15 v = 4) := by decide +kernel

/-! ## The bijection -/

/-- Where the labels 0, 1, … of the text go. -/
def moved (r : Raw 0) : List Nat := (List.range r.size).map r.move.to

theorem moves : moved bothR = [0, 2, 3, 1] ∧ moved nestedR = [0, 3, 2, 1] ∧ moved aliasedR = [0, 1, 4, 3, 2] ∧
    moved belowR = [2, 0, 1] := by decide +kernel

/-- What an observer sees who keeps the names: the map of each answer. -/
def trace (p : Program KicsLean.Bool.L) (budget : Nat) : List DecisionMap := (searchAt p 1 budget).answers.map (·.map)

/-- **A run that was cut** gives the same values too, with a map where the names are moved. The budget is four nodes of seven,
and there is one answer. -/
theorem cut_run : (searchAt belowR.lateRun 1 4).flags.budgetCut = true ∧ (trace belowR.lateRun 4).length = 1 ∧
    trace belowR.lateRun 4 = (trace belowR.run 4).map (REP13.renM (REP85.sites .root belowR.move)) := by decide +kernel

/-! ## What fails -/

/-- **The traces are not equal**: an observer who sees the names can tell the two orders apart, for each of the four texts. So
`late_search` can't be stated without the bijection. -/
theorem traces_differ : trace bothR.lateRun 31 ≠ trace bothR.run 31 ∧ trace nestedR.lateRun 7 ≠ trace nestedR.run 7 ∧
    trace aliasedR.lateRun 31 ≠ trace aliasedR.run 31 ∧ trace belowR.lateRun 15 ≠ trace belowR.run 15 := by decide +kernel

/-- So the generated program is not the translation with the labels in the order of the text. -/
theorem not_old : ¬ Agrees Bool.L.refIso bothDraw.L bothR := fun h => by
  have e : bothR.lateRun 1 .root = bothR.run 1 .root := (both_agrees 1 .root).symm.trans (h 1 .root)
  refine traces_differ.1 ?_
  unfold trace searchAt
  rw [e]

/-- **The world of the other order.** For `nestedEq` it names an operator instead of a draw, and each value counts double. For
`bothDraw` it has the same names in another order, each with two alternatives, and the count can't show the mistake. -/
theorem old_world : (∀ v, counted (fun s => nestedR.world (.at s)) nestedEq.L .root 1 7 v = 2) ∧
    (∀ v, counted (fun s => bothR.world (.at s)) bothDraw.L .root 1 31 v = if v then 12 else 4) := by decide +kernel

/-- A coin in one branch, and a draw with three alternatives in the other. -/
def unevenR : Raw 0 := .bind .free (.test (.var 0) (.pick false [true, true]) coin)

/-- **With unequal draws it shows**: the same names, and for `true` 8 instead of 7. -/
theorem uneven : (unevenR.world .top).map Prod.fst ≠ (unevenR.lateWorld .top).map Prod.fst ∧
    (∀ v, unevenR.ways v = if v then 7 else 5) ∧
    (∀ v, shares (unevenR.lateWorld .top) (occurrences REP31.bit v (searchAt unevenR.lateRun 1 20).answers) = unevenR.ways v) ∧
    ∀ v, shares (unevenR.world .top) (occurrences REP31.bit v (searchAt unevenR.lateRun 1 20).answers) =
      if v then 8 else 5 := by decide +kernel

/-- **Each exchange is needed.** `bothR` has no operator with a draw below it, so only the exchange of the branches moves its
labels. `nestedR` has no draw in a branch, so only the exchange of operator and operands does. Both have other labels than the
text. -/
theorem each_exchange : (bothR.late 0).1 ≠ bothR.label ∧ (nestedR.late 0).1 ≠ nestedR.label :=
  ⟨fun h => absurd (congrArg (fun p => p.draws.map Prod.fst) h) (by decide),
    fun h => absurd (congrArg (fun p => p.draws.map Prod.fst) h) (by decide)⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP85.late_move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_move
/-- info: 'Cleap.REP85.late_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_trans
/-- info: 'Cleap.REP85.late_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_search
/-- info: 'Cleap.REP85.late_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_visible
/-- info: 'Cleap.REP85.late_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_world
/-- info: 'Cleap.REP85.late_shares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_shares
/-- info: 'Cleap.REP85.late_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.late_fresh
/-- info: 'Cleap.REP85.lateTrans_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.lateTrans_eq
/-- info: 'Cleap.REP85.Late.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP85.Late.count
/-- info: 'Cleap.Tests.REP85Client.both_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both_agrees
/-- info: 'Cleap.Tests.REP85Client.nested_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested_agrees
/-- info: 'Cleap.Tests.REP85Client.aliased_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms aliased_agrees
/-- info: 'Cleap.Tests.REP85Client.below_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms below_agrees
/-- info: 'Cleap.Tests.REP85Client.both_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both_count
/-- info: 'Cleap.Tests.REP85Client.nested_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested_count
/-- info: 'Cleap.Tests.REP85Client.aliased_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms aliased_count
/-- info: 'Cleap.Tests.REP85Client.below_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms below_count
/-- info: 'Cleap.Tests.REP85Client.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runs
/-- info: 'Cleap.Tests.REP85Client.traces_differ' depends on axioms: [propext] -/
#guard_msgs in #print axioms traces_differ
/-- info: 'Cleap.Tests.REP85Client.not_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_old
/-- info: 'Cleap.Tests.REP85Client.old_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms old_world
/-- info: 'Cleap.Tests.REP85Client.uneven' depends on axioms: [propext] -/
#guard_msgs in #print axioms uneven

end Cleap.Tests.REP85Client
