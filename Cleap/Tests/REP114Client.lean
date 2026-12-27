import Cleap.Bridge.REP114Interval
import Cleap.Tests.REP104Client
import Cleap.Tests.REP107Client
import Cleap.Tests.REP114Queries

/-!
# Cleap.Tests.REP114Client: intervals for four queries and two worlds with an empty type (step REP114)

doc/TASK-LEAN-AFTER-1033.md, "REP114"; `Cleap/Bridge/REP114Interval.lean`; doc/reports/REPORT-REP114.md. The queries are in
`Cleap/Tests/REP114Queries.lean`, with those of steps REP104 and REP107. This module imports them.

1. `hopeless`: neither the search's failures nor those from the shape of the term are enough, and both together are.
2. **Overlap**: with one more unit of fuel the search closes what the shape had shown. The sum would take 2 assignments off twice.
3. `hopeful` and `half`: a branch that is cut at fuel 0 and succeeds at fuel 1. It is in no set of failures.
4. Bounds from one run and failures from another.
5. A world without assignments, and a cut path without any.
6. Answers and assignments are different numbers.
-/

namespace Cleap.Tests.REP114Client

open Cleap.REP24 (round occurrences)
open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP51 (World size valued)
open Cleap.REP59 (mass Typed)
open Cleap.REP69 (count)
open Cleap.REP76 (Follows ofTm ways reads)
open Cleap.REP96 (Setting refined refer setting worldOf)
open Cleap.REP107 (Dead meaning)
open Cleap.REP114
open Cleap.Tests.REP51Nested (empty)
open Cleap.Tests.REP96Client (fixed vacant lateP late_setting)
open Cleap.Tests.REP104Queries
open Cleap.Tests.REP104Client (halfS)
open Cleap.Tests.REP107Queries
open Cleap.Tests.REP107Client
open Cleap.Tests.REP114Queries
open KicsLean (Program Refining)

abbrev twiceS := ofTm (source% twice)

theorem half_follows : Follows half.L halfS := agreement% half
theorem twice_follows : Follows twice.L twiceS := agreement% twice

/-- What the client says: the interval of `true`, that of `false`, and whether it has a proof that they are the counts. -/
structure Said where
  yes : Nat × Nat
  no : Nat × Nat
  exact : Bool
  deriving DecidableEq

def Said.of {text : Bool → Nat} (i : Interval text) : Said :=
  ⟨(i.low true, i.high true), (i.low false, i.high false), i.exact?.isSome⟩

/-- The client after a run of a query, with a set of failures. -/
def says {q : Program _root_.Bool.L} {o : Option (Raw 0)} (h : Follows q o) (hS : reads o = true) (n budget : Nat)
    (F : Dead (worldOf o) (refined h)) : Said :=
  .of (interval (setting h hS) F (lower_count (setting h hS) n budget))

/-! ## A cut that can only fail -/

/-- The failures from the shape of the term: the path to the cut match of `hopeless`. -/
def shape : Dead (worldOf hopelessS) (refined hopeless_follows) := .dying toCut 0 fun m _ => hopeless_dies m

/-- **Fuel 0.** Without failures the interval is that of step REP104. The failures of the search, or those of the shape, take 2
off. With both the bounds meet, and the client returns the counts with their proof. -/
theorem hopeless_rows : says hopeless_follows rfl 0 60 .none = ⟨(2, 6), (2, 6), false⟩ ∧
    says hopeless_follows rfl 0 60 (closed hopeless_follows rfl 0 60) = ⟨(2, 4), (2, 4), false⟩ ∧
    says hopeless_follows rfl 0 60 shape = ⟨(2, 4), (2, 4), false⟩ ∧
    says hopeless_follows rfl 0 60 ((closed hopeless_follows rfl 0 60).or shape) = ⟨(2, 2), (2, 2), true⟩ ∧
    (ways hopelessS true, ways hopelessS false) = (2, 2) := by decide +kernel

/-- **Overlap.** At fuel 1 the search closes 4 assignments, and the 2 of the shape are among them. Joined there are 4. The sum of
the two numbers is 6, and it would leave nothing for `true`, where 2 is right. -/
theorem overlap : (closed hopeless_follows rfl 1 60).mass = 4 ∧ shape.mass = 2 ∧
    (both (closed hopeless_follows rfl 1 60) shape).mass = 2 ∧ ((closed hopeless_follows rfl 1 60).or shape).mass = 4 ∧
    size (worldOf hopelessS) [] - 2 - (4 + 2) < ways hopelessS true ∧
    says hopeless_follows rfl 1 60 ((closed hopeless_follows rfl 1 60).or shape) = ⟨(2, 2), (2, 2), true⟩ := by decide +kernel

/-- At fuel 0 the two sets have nothing in common. -/
theorem no_overlap : (both (closed hopeless_follows rfl 0 60) shape).mass = 0 := by decide +kernel

/-! ## A branch that succeeds later -/

/-- **`hopeful` has the same search at fuel 0**, and its interval stays open. The count of `true` is 3. At fuel 1 the bounds meet.
-/
theorem hopeful_rows : says hopeful_follows rfl 0 60 (closed hopeful_follows rfl 0 60) = ⟨(2, 4), (2, 4), false⟩ ∧
    says hopeful_follows rfl 1 60 (closed hopeful_follows rfl 1 60) = ⟨(3, 3), (2, 2), true⟩ ∧
    (ways hopefulS true, ways hopefulS false) = (3, 2) := by decide +kernel

/-- **To take the cut path for a failure would be wrong**: it has 2 assignments, and with them 2 are left for `true`. -/
theorem cut_no_failure : mass (worldOf hopefulS) (round (refer hopeful.L 0 KicsLean.Supply.root) 60).1.cut = 2 ∧
    size (worldOf hopefulS) [] - 2 - ((closed hopeful_follows rfl 0 60).mass + 2) < ways hopefulS true := by decide +kernel

/-- **By the theorem**: no set of failures makes the bounds meet at fuel 0. -/
theorem hopeful_open (F : Dead (worldOf hopefulS) (refined hopeful_follows)) (v : Bool) :
    (count (worldOf hopefulS) bit (refined hopeful_follows).run 0 60).low v ≠
      high F (count (worldOf hopefulS) bit (refined hopeful_follows).run 0 60).low v := fun e =>
  (hopeful_refused F).2 ((meet_iff (setting hopeful_follows rfl) F (lower_count (setting hopeful_follows rfl) 0 60) v).mp e)

/-- **`half`**: no assignment fails. At fuel 0 the interval of `false` is 0 to 2, and 1 is right. At fuel 1 the bounds meet with
no failure at all. -/
theorem half_rows : says half_follows rfl 0 60 .none = ⟨(2, 4), (0, 2), false⟩ ∧
    says half_follows rfl 0 60 (closed half_follows rfl 0 60) = ⟨(2, 4), (0, 2), false⟩ ∧
    says half_follows rfl 1 60 .none = ⟨(3, 3), (1, 1), true⟩ ∧ (ways halfS true, ways halfS false) = (3, 1) := by
  decide +kernel

/-- **By the theorem**, every set of failures of `half` is empty. -/
theorem half_none (F : Dead (worldOf halfS) (refined half_follows)) : F.mass = 0 := by
  have h := Cleap.REP107.books (setting half_follows rfl) F
  rw [show ways halfS true = 3 from rfl, show ways halfS false = 1 from rfl,
    show size (worldOf halfS) [] = 4 by decide +kernel] at h
  omega

/-! ## Two runs -/

/-- **Bounds from one run and failures from another.** The search at fuel 1 has closed all 4 assignments that fail. With them the
counts of fuel 0 are certified, and no proof about the shape is needed. After 3 nodes nothing was counted yet, and 4 is left. -/
theorem two_runs : says hopeless_follows rfl 0 60 (closed hopeless_follows rfl 1 60) = ⟨(2, 2), (2, 2), true⟩ ∧
    says hopeless_follows rfl 0 3 (closed hopeless_follows rfl 1 60) = ⟨(0, 4), (0, 4), false⟩ := by decide +kernel

/-! ## Empty types -/

/-- One unknown of an empty type. The program answers `true`, and never reads it. -/
def nobody : World := [([0], empty)]

theorem nobody_setting : Setting nobody bit (fixed .true) (fun _ => 0) where
  typed _ := .of_within (by decide) .true .true
  reads _ b := Cleap.REP31.reads_of_settled .true b
  reached n := ⟨n, Nat.le_refl n, fun _ => Cleap.Tests.REP104Client.nothing_counted _ _⟩

/-- **A world without assignments**: all bounds are 0, at any budget, although the runtime's search has an answer. -/
theorem nobody_rows : size nobody [] = 0 ∧
    [0, 60].map (fun b => Said.of (interval nobody_setting .none (lower_count nobody_setting 0 b))) =
      [⟨(0, 0), (0, 0), true⟩, ⟨(0, 0), (0, 0), true⟩] ∧
    ((KicsLean.searchAt (fixed .true).run 0 60).answers.map bit) = [true] := by decide +kernel

/-- **A cut path without assignments** leaves the interval closed: `vacant` of step REP96, at fuel 0. -/
theorem vacant_rows : (count vacant bit lateP.run 0 60).reply.flags.narrowingCut = true ∧
    Said.of (interval late_setting .none (lower_count late_setting 0 60)) = ⟨(1, 1), (0, 0), true⟩ := by decide +kernel

/-! ## Answers and assignments -/

/-- What the answers with `true` are: their number, and the number of their assignments. -/
def answers (n budget : Nat) : Nat × Nat :=
  let c := count (worldOf twiceS) bit (refer twice.L) n budget
  ((occurrences bit true c.reply.answers).length, c.low true)

/-- **Three numbers for `true`.** There is one value, the search has two answers with it, and they stand for 6 of 8 assignments.
The other 2 fail. The interval is about the last number. With the number of answers in place of the assignments, 8 - 2 - 2 = 4
would bound the count of `false`, where nothing is left. -/
theorem twice_rows : answers 1 60 = (2, 6) ∧ (ways twiceS true, ways twiceS false) = (6, 0) ∧
    size (worldOf twiceS) [] = 8 ∧ (closed twice_follows rfl 1 60).mass = 2 ∧
    says twice_follows rfl 1 60 (closed twice_follows rfl 1 60) = ⟨(6, 6), (0, 0), true⟩ ∧
    answers 0 60 = (1, 4) ∧ says twice_follows rfl 0 60 (closed twice_follows rfl 0 60) = ⟨(4, 8), (0, 4), false⟩ := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP114.inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inside
/-- info: 'Cleap.REP114.high_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms high_gap
/-- info: 'Cleap.REP114.high_best' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms high_best
/-- info: 'Cleap.REP114.interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms interval
/-- info: 'Cleap.REP114.interval_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms interval_exact
/-- info: 'Cleap.REP114.high_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms high_search
/-- info: 'Cleap.REP114.high_points' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms high_points
/-- info: 'Cleap.REP114.or_and' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms or_and

end Cleap.Tests.REP114Client
