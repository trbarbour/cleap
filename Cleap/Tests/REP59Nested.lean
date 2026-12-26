import Cleap.Bridge.REP59Interval
import Cleap.Tests.REP51Nested

/-!
# Cleap.Tests.REP59Nested: bounds on counts of nested values (step REP59)

doc/TASK-LEAN-AFTER-754.md, "REP59"; `Cleap/Bridge/REP59Interval.lean`; doc/reports/REPORT-REP59.md. The types and queries are
those of step REP51: `Outer` has six values, `Two` has five, and `none | some (e : Empty)` has one.

1. The bounds at every budget, for the six values, for an alias and for a merge, against ordinary Lean types.
2. A cut whose waiting path stands for nothing. What the queue, the reply and the waiting assignments say.
3. One traversal for the reply and the bounds.
4. Another fuel, and broken controls.
-/

namespace Cleap.Tests.REP59Nested

open Cleap.REP24 (round)
open Cleap.REP31 (bit Settled reads_of_settled)
open Cleap.REP41 (Ty Val all)
open Cleap.REP50 (Between)
open Cleap.REP51 Cleap.REP59 Cleap.Tests.REP51Nested
open KicsLean (searchAt)

/-- For each budget: the lower bound, the upper bound, and the number of waiting paths. -/
def row (W : World) (t : Ref) (v : Bool) (budgets : List Nat) : List (Nat × Nat × Nat) := budgets.map fun b =>
  let i := between W bit t b v
  (i.low, i.high, (round t b).2.length)

/-! ## The bounds at every budget -/

/-- **The six values.** Five give `true` and one gives `false`. -/
theorem six : row one innerT true [0, 1, 2, 3, 4, 5] = [(0, 6, 1), (0, 6, 2), (1, 6, 1), (1, 6, 2), (1, 5, 1), (5, 5, 0)] ∧
    row one innerT false [0, 1, 2, 3, 4, 5] = [(0, 6, 1), (0, 6, 2), (0, 5, 1), (0, 5, 2), (1, 5, 1), (1, 1, 0)] := by
  decide +kernel

/-- **An alias**: `c =:= y` leaves 5 of the 25 waiting pairs, so the upper bound falls before there is an answer. And a merge
below two constructors. -/
theorem alias_rows : row withTwo sharedT true [1, 2, 3, 4] = [(0, 30, 2), (0, 25, 1), (0, 5, 1), (5, 5, 0)] ∧
    row withTwo sharedT false [1, 2, 3, 4] = [(0, 30, 2), (5, 30, 1), (5, 10, 1), (5, 5, 0)] ∧
    row pair mergeT true [5, 6, 7, 8, 9, 10] = [(0, 24, 2), (0, 20, 1), (0, 4, 1), (0, 4, 2), (0, 2, 1), (2, 2, 0)] := by
  decide +kernel

theorem typed : Typed one innerT ∧ Typed withTwo sharedT ∧ Typed pair clash := by
  refine ⟨.of_within (by decide) within.1 good.1, .of_within (by decide) within.2.1 good.2.1, .of_within (by decide) ?_ ?_⟩
  · exact case_within rfl ⟨rfl, rfl⟩ .false (case_within rfl ⟨rfl, rfl⟩ (same_within (by decide) (case_within rfl ⟨rfl, rfl⟩ .true
      (.guard (fun _ e => by cases e; exact ⟨by decide, trivial⟩) .true))) .false)
  · exact case_good trivial .false (case_good c_scope (same_good trivial trivial (case_good trivial .true
      (.guard (guard_good ⟨⟨trivial, 1, List.mem_cons_self, Nat.one_pos⟩, fun _ e => (nomatch e), trivial⟩) .true))) .false)

/-! ### The decoding -/

def bitOf : Val bitTy → Bool
  | .con (.here _) => false
  | .con (.there _) => true

def twoOf : Val two → Two
  | .con (.here _) => .none
  | .con (.there (.here (.pair a (.pair b _)))) => .two (bitOf a) (bitOf b)

def outerOf : Val outer → Outer
  | .con (.here _) => .none
  | .con (.there (.here (.pair v _))) => .some (twoOf v)

def oneOf : Val (record one) → Outer
  | .pair v _ => outerOf v
def bothOf : Val (record withTwo) → Outer × Two
  | .pair v (.pair w _) => (outerOf v, twoOf w)

def everyBoth : List (Outer × Two) := Outer.every.flatMap fun x => Two.every.map (x, ·)

/-- `innerT` and `sharedT` on ordinary Lean values. -/
def inner : Outer → Option Bool
  | .none => some true
  | .some .none => some false
  | .some (.two ..) => some true
def shared : Outer × Two → Option Bool
  | (.none, _) => some false
  | (.some c, y) => if c = y then some true else none

/-- **The decodings read each source value exactly once**, in the usual order. -/
theorem decodings : (all (record one)).map oneOf = Outer.every ∧ (all (record withTwo)).map bothOf = everyBoth := by
  decide +kernel

/-- **By the theorem, at every budget**: the numbers of ordinary Lean values with the result `v` lie between the bounds. -/
theorem enclosed (budget : Nat) (v : Bool) :
    ((between one bit innerT budget v).low ≤ (Outer.every.countP fun x => decide (inner x = some v)) ∧
      (Outer.every.countP fun x => decide (inner x = some v)) ≤ (between one bit innerT budget v).high) ∧
    ((between withTwo bit sharedT budget v).low ≤ (everyBoth.countP fun x => decide (shared x = some v)) ∧
      (everyBoth.countP fun x => decide (shared x = some v)) ≤ (between withTwo bit sharedT budget v).high) :=
  ⟨source_between typed.1 oneOf (.of_eq decodings.1) (by cases v <;> decide +kernel) budget
      (reads_of_settled settled.1 budget),
    source_between typed.2.1 bothOf (.of_eq decodings.2) (by cases v <;> decide +kernel) budget
      (reads_of_settled settled.2.1 budget)⟩

theorem lean_counts : (Outer.every.countP fun x => decide (inner x = some true)) = 5 ∧
    (everyBoth.countP fun x => decide (shared x = some true)) = 5 := by decide

/-! ## A cut whose waiting path stands for nothing -/

/-- `x : none | some (e : Empty)`. -/
def hollow : World := [([0], opt empty)]
/-- `match x with | none => true | some _ => false`. -/
def isNone : Ref := caseOpt x .true .false

theorem hollow_typed : Typed hollow isNone :=
  .of_within (by decide) (case_within rfl ⟨rfl, rfl⟩ .true .false) (case_good trivial .true .false)

theorem isNone_settled : Settled isNone := settled_case .true .false fun _ => .fail

/-- **The budget ran out after two nodes, a path waits, and it has no completion**: it says `some _`, whose child has no value.
The bounds are 1 and 1. -/
theorem hollow_cut : (round isNone 2).2 = [[(x, .ctor 1 1)]] ∧ size hollow [(x, .ctor 1 1)] = 0 ∧
    (searchAt (run isNone) 0 2).flags.budgetCut = true ∧ between hollow bit isNone 2 true = ⟨1, 1⟩ ∧
    between hollow bit isNone 2 false = ⟨0, 0⟩ := by decide +kernel

/-- **By the theorem, the count is already right**, now and at every larger budget. -/
theorem hollow_exact (budget : Nat) (h : 2 ≤ budget) (v : Bool) :
    between hollow bit isNone budget v = ⟨valued hollow isNone v, valued hollow isNone v⟩ :=
  meet_exact hollow_typed (by decide +kernel) h (reads_of_settled isNone_settled 2) v

/-- **The unknown itself has a value here**, so a value for each unknown isn't enough for `meet_iff_reply`. Every type inside must
have one. -/
theorem hollow_full : (opt empty).size = 1 ∧ full (opt empty) = false ∧ full outer = true ∧ full two = true := by decide

/-- For the six values the reply does tell, by the theorem: every type inside has a value. -/
theorem full_reply (budget : Nat) (v : Bool) : (between one bit innerT budget v).low = (between one bit innerT budget v).high ↔
    (searchAt (run innerT) 0 budget).flags.budgetCut = false :=
  meet_iff_reply (by decide) bit (run innerT) 0 budget v

/-- `match x with | none => true | some _ => (innerT for an unknown y)`. -/
def below : Ref := caseOpt x .true (caseOpt y .true (caseTwo d .false .true))

/-- **What it saves**: the count is known after 2 nodes. The reply says "cut" until 7. -/
theorem saved : row [([0], opt empty), ([1], outer)] below true [1, 2, 3, 4, 5, 6, 7] =
      [(0, 6, 2), (6, 6, 1), (6, 6, 2), (6, 6, 1), (6, 6, 2), (6, 6, 1), (6, 6, 0)] := by decide +kernel

/-- **An unknown without values that nobody reads**: nothing has an assignment, so the bounds meet before the first node. -/
theorem nothing : row [([0], outer), ([1], empty)] innerT true [0, 1, 2, 5] = [(0, 0, 1), (0, 0, 2), (0, 0, 1), (0, 0, 0)] := by
  decide +kernel

/-- **Waiting assignments need not give a value.** One path waits, with one assignment, and a guard refuses it later. So positive
waiting assignments say that the count isn't known yet, and not that it will rise. -/
theorem refused : row pair clash true [4, 5, 6] = [(0, 25, 2), (0, 1, 1), (0, 0, 0)] := by decide +kernel

/-! ## One traversal -/

/-- **The reply is the runtime's**, by the theorem, and the bounds come with it. -/
theorem same_reply (budget : Nat) : (measured one bit (run innerT) 0 budget).1 = searchAt (run innerT) 0 budget ∧
    ∀ v, (measured one bit (run innerT) 0 budget).2 v = between one bit innerT budget v :=
  ⟨measured_reply one bit (run innerT) 0 budget, measured_between one bit (run innerT) 0 budget⟩

theorem measured_four : (measured one bit (run innerT) 0 4).1.answers.length = 2 ∧
    (measured one bit (run innerT) 0 4).1.nodes = 4 ∧ (measured one bit (run innerT) 0 4).1.flags.budgetCut = true ∧
    (measured one bit (run innerT) 0 4).2 true = ⟨1, 5⟩ ∧ (measured one bit (run innerT) 0 4).2 false = ⟨1, 5⟩ := by
  decide +kernel

/-! ## Another fuel, and broken controls -/

/-- `innerT`, whose inner match needs one unit of fuel. -/
def fueled : KicsLean.Program Ref := fun n _ => match n with
  | 0 => caseOpt x .true .cut
  | _ + 1 => innerT

/-- **The bounds are about one fuel.** At fuel 0 they meet at 1, which is the count at fuel 0. At fuel 1 it is 5. -/
theorem one_fuel : between one bit (fueled 0 []) 3 true = ⟨1, 1⟩ ∧ valued one (fueled 0 []) true = 1 ∧
    between one bit (fueled 1 []) 5 true = ⟨5, 5⟩ ∧ (searchAt fueled 0 3).flags.narrowingCut = true := by decide +kernel

/-- **An unknown listed twice**: 30 assignments give `true`, and the bounds say 17. `Typed.nodup` fails. -/
theorem listed_twice : between [([0], outer), ([0], outer)] bit innerT 5 true = ⟨17, 17⟩ ∧
    valued [([0], outer), ([0], outer)] innerT true = 30 ∧ ¬ Typed [([0], outer), ([0], outer)] innerT :=
  ⟨by decide +kernel, by decide +kernel, fun h => absurd h.nodup (by decide)⟩

/-- **A wrong type for the unknown**, `none | some (b : Bool)`: its paths don't fit, and the lower bound is above the count. -/
theorem wrong_type : between [([0], opt bitTy)] bit innerT 5 true = ⟨2, 2⟩ ∧ valued [([0], opt bitTy)] innerT true = 1 ∧
    ¬ Typed [([0], opt bitTy)] innerT :=
  ⟨by decide +kernel, by decide +kernel, fun h => absurd (h.linked 2 [(c, .ctor 1 2), (x, .ctor 1 1)] (by decide +kernel))
    (by decide)⟩

/-- **A result that nobody reads**: `x` itself, an unknown bit. Read as `false`, both bounds for `true` are 0, and one assignment
gives `true`. -/
theorem unread : between [([0], bitTy)] bit (.hole x) 1 true = ⟨0, 0⟩ ∧ valued [([0], bitTy)] (.hole x) true = 1 := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP59.size_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms size_zero_iff
/-- info: 'Cleap.REP59.valued_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms valued_between
/-- info: 'Cleap.REP59.source_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms source_between
/-- info: 'Cleap.REP59.nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP59.nested
/-- info: 'Cleap.REP59.meet_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meet_exact
/-- info: 'Cleap.REP59.meet_iff_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meet_iff_reply
/-- info: 'Cleap.REP59.measured_reply' does not depend on any axioms -/
#guard_msgs in #print axioms measured_reply
/-- info: 'Cleap.REP59.measured_between' depends on axioms: [propext] -/
#guard_msgs in #print axioms measured_between
/-- info: 'Cleap.Tests.REP59Nested.enclosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enclosed
/-- info: 'Cleap.Tests.REP59Nested.hollow_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hollow_exact

end Cleap.Tests.REP59Nested
