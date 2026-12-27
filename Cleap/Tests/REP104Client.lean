import Cleap.Bridge.REP104Upper
import Cleap.Bridge.REP76Agree
import Cleap.Tests.REP104Queries
import Cleap.Tests.REP59Nested

/-!
# Cleap.Tests.REP104Client: the bounds of a source while its search is cut (step REP104)

doc/TASK-LEAN-AFTER-1017.md, "REP104"; `Cleap/Bridge/REP104Upper.lean`; doc/reports/REPORT-REP104.md. The queries are in
`Cleap/Tests/REP104Queries.lean`, and this module imports them. A search of a query is that of `refer q`, carried back
(`REP67.searchAt_ref`).

1. `half`, cut at fuel 0: the waiting assignments give a wrong upper bound, the world gives a right one, at every budget.
2. `fails`: a gap that stays when the search has ended, since two assignments fail.
3. `unused`: a draw that nothing reads belongs to the world. The numbers of answers aren't those of assignments.
4. Worlds without assignments.
5. The premise can't be left out.
-/

namespace Cleap.Tests.REP104Client

open Cleap.REP24 (occurrences)
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP51 (World shares valued size)
open Cleap.REP59 (Typed)
open Cleap.REP69 (count)
open Cleap.REP76 (Follows ofTm ways)
open Cleap.REP104
open Cleap.Tests.REP104Queries
open Cleap.Tests.REP51Nested (case_within case_good settled_case opt empty)
open Cleap.Tests.REP59Nested (hollow isNone)
open KicsLean (Program Supply)

abbrev Ref := KicsLean.Bool.L

/-- The program of a query over the reference's bits. -/
def refer (q : Program _root_.Bool.L) : Program Ref := fun n s => (q n s).toRef

abbrev failsS := ofTm (source% fails)
abbrev unusedS := ofTm (source% unused)
abbrev halfS := ofTm (source% half)

/-- The texts are those of the queries. -/
theorem texts : Follows fails.L failsS ∧ Follows unused.L unusedS ∧ Follows half.L halfS :=
  ⟨agreement% fails, agreement% unused, agreement% half⟩

/-- **What the source says**: the ways to `true` and to `false`, those that give nothing, and all assignments. -/
theorem sources : [failsS, unusedS, halfS].map (fun o => (ways o true, ways o false, lost o, size (worldOf o) [])) =
    [(1, 1, 2, 4), (2, 2, 0, 4), (3, 1, 0, 4)] := by decide +kernel

/-- What a client can say after a run. -/
structure Said where
  low : Nat × Nat
  wait : Nat
  /-- The upper bounds of `true` and of `false`. -/
  high : Nat × Nat
  /-- Step REP69's flag, and the runtime's flag for a match that was cut. -/
  exact : Bool
  cut : Bool
  deriving DecidableEq

def said (q : Program _root_.Bool.L) (W : World) (n budget : Nat) : Said :=
  let c := count W bit (refer q) n budget
  ⟨(c.low true, c.low false), c.wait, ((bounds W c true).high, (bounds W c false).high), c.exact, c.reply.flags.narrowingCut⟩

/-! ## A match that was cut -/

/-- **At fuel 0 the waiting assignments are no upper bound.** Nothing waits after 5 nodes, and `false` was counted 0 times, but
the source gives it once. The world leaves 4 - 2 = 2 for it. At fuel 1 all is counted. -/
theorem half_rows : [2, 3, 4, 5, 60].map (said half.L (worldOf halfS) 0) =
      [⟨(0, 0), 4, (4, 4), false, false⟩, ⟨(2, 0), 2, (4, 2), false, false⟩, ⟨(2, 0), 1, (4, 2), false, true⟩,
        ⟨(2, 0), 0, (4, 2), true, true⟩, ⟨(2, 0), 0, (4, 2), true, true⟩] ∧
    said half.L (worldOf halfS) 1 60 = ⟨(3, 1), 0, (3, 1), true, false⟩ := by decide +kernel

theorem waiting_fails : let c := count (worldOf halfS) bit (refer half.L) 0 60
    c.low false + c.wait < ways halfS false ∧ ways halfS false < (bounds (worldOf halfS) c false).high := by decide +kernel

theorem half_typed : Typed (worldOf halfS) (refer half.L 0 Supply.root) :=
  .of_within (by decide) (case_within rfl ⟨rfl, rfl⟩ (case_within rfl ⟨rfl, rfl⟩ .cut .cut) .true)
    (case_good trivial (case_good trivial .cut .cut) .true)

theorem half_settled : Settled (refer half.L 0 Supply.root) :=
  settled_case (settled_case .cut .cut fun _ => .fail) .true fun _ => .fail

/-- **By the theorems, at every budget**: at fuel 0 the source lies between the bounds. -/
theorem half_bounds (budget : Nat) (v : Bool) :
    let i := bounds (worldOf halfS) (count (worldOf halfS) bit (refer half.L) 0 budget) v
    i.low ≤ ways halfS v ∧ ways halfS v ≤ i.high :=
  bounds_text (lower_run half_typed (reads_of_settled half_settled) (by decide +kernel)) v

/-! ## Assignments that fail -/

/-- **A strict gap.** The search has ended, both numbers are right, and each upper bound is 3, not 1. The two assignments that
fail make the difference. No match was cut, so the waiting assignments bound the source too, more tightly: 2 after 1 node. -/
theorem fails_rows : [0, 1, 2, 3, 4, 60].map (said fails.L (worldOf failsS) 1) =
    [⟨(0, 0), 4, (4, 4), false, false⟩, ⟨(0, 0), 2, (4, 4), false, false⟩, ⟨(0, 0), 2, (4, 4), false, false⟩,
      ⟨(0, 1), 1, (3, 4), false, false⟩, ⟨(1, 1), 0, (3, 3), true, false⟩, ⟨(1, 1), 0, (3, 3), true, false⟩] := by
  decide +kernel

/-- **By the theorem**: no lower bounds, however good, give an upper bound that is met here. -/
theorem fails_strict {low : Bool → Nat} (h : Lower (ways failsS) low) (v : Bool) :
    ways failsS v < top (size (worldOf failsS) []) low v :=
  Nat.lt_of_le_of_ne (upper (accounts_text failsS) (h _)) fun e =>
    absurd ((upper_meets (accounts_text failsS) h v).mp e.symm).1 (by decide +kernel)

/-! ## A draw that nothing reads, and answers -/

/-- **An answer isn't an assignment.** `unused` has one answer of each value, and each stands for two assignments. What the other
answers leave of all answers is 1, and the source gives each value twice. -/
theorem unused_answers : let c := count (worldOf unusedS) bit (refer unused.L) 1 60
    said unused.L (worldOf unusedS) 1 60 = ⟨(2, 2), 0, (2, 2), true, false⟩ ∧
    c.reply.answers.map bit = [false, true] ∧
    c.reply.answers.length - (occurrences bit false c.reply.answers).length < ways unusedS true := by decide +kernel

/-- **The draw belongs to the world.** With the smaller world for the size, and the right one for the lower bounds, 0 is left for
`true`. With the smaller world for both, each number is half of the source's. -/
theorem unused_world : let small : World := (worldOf unusedS).take 1
    top (size small []) (count (worldOf unusedS) bit (refer unused.L) 1 60).low true = 0 ∧
    said unused.L small 1 60 = ⟨(1, 1), 0, (1, 1), true, false⟩ ∧ ways unusedS true = 2 := by decide +kernel

/-! ## No assignments -/

/-- A world with an unknown of an empty type has no assignment. The term has an answer `true` there, and it stands for none. Both
bounds are 0, before the search and after it. -/
theorem nothing_there : let W : World := [([0], empty)]
    size W [] = 0 ∧ (count W bit (fun _ _ => .choice (.prog [1]) [0, 0] fun _ => .true) 0 60).wait = 0 ∧
    [0, 60].map (fun b => (bounds W (count W bit (fun _ _ => (.true : Ref)) 0 b) true)) = [⟨0, 0⟩, ⟨0, 0⟩] ∧
    ((KicsLean.searchAt (fun _ _ => (.true : Ref)) 0 60).answers.map bit) = [true] := by decide +kernel

/-- **By the theorem**, for any term. -/
theorem nothing_counted (t : Ref) (v : Bool) : valued [([0], empty)] t v = 0 :=
  Cleap.REP104.empty (accounts_term _ t) (by decide) v

/-- **An answer can stand for no assignment.** `hollow` has one assignment, and it gives `true`. The runtime also answers `false`,
on the path `some _`, which has no value. If this answer counted as an assignment, nothing would be left for `true`. -/
theorem hollow_answers : let l := (KicsLean.searchAt (Cleap.Tests.REP51Nested.run isNone) 0 60).answers
    valued hollow isNone true = 1 ∧ size hollow [] = 1 ∧
    ((occurrences bit false l).length, shares hollow (occurrences bit false l)) = (1, 0) ∧
    size hollow [] - (occurrences bit false l).length = 0 ∧
    top (size hollow []) (fun v => shares hollow (occurrences bit v l)) true = 1 := by decide +kernel

/-! ## The premise -/

/-- **The premise is about the source.** The count of `unused` isn't a lower bound for `half`, although the worlds have the same
size. What it leaves for `true` is 2, and `half` has 3 ways. The premise can be decided, and it is false. -/
theorem premise_needed : let c := count (worldOf unusedS) bit (refer unused.L) 1 60
    size (worldOf unusedS) [] = size (worldOf halfS) [] ∧ ¬ Lower (ways halfS) c.low ∧
    (bounds (worldOf halfS) c true).high < ways halfS true := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP104.gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gap
/-- info: 'Cleap.REP104.upper_best' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms upper_best
/-- info: 'Cleap.REP104.accounts_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms accounts_term
/-- info: 'Cleap.REP104.bounds_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bounds_text
/-- info: 'Cleap.Tests.REP104Client.half_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms half_bounds

end Cleap.Tests.REP104Client
