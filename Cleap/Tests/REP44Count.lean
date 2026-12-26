import Cleap.Bridge.REP44Source
import Cleap.Tests.REP35Supply
import Cleap.Tests.REP36Nodes

/-!
# Cleap.Tests.REP44Count: counts from the source alone, and where each condition is needed (step REP44)

doc/TASK-LEAN-AFTER-692.md, "REP44"; `Cleap/Bridge/REP44Source.lean`; doc/reports/REPORT-REP44.md.

1. Tight cases: the budget from the source is the least one. Wasteful cases: it is enough and isn't the least.
2. A run with too few nodes, a run without fuel, and a result that isn't read.
3. Other places in the supply, other first labels, and a world with the wrong names.
-/

namespace Cleap.Tests.REP44Count

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35
open Cleap.Tests.REP31Links Cleap.Tests.REP35Supply Cleap.Tests.REP36Nodes
open KicsLean (searchAt)

/-- The bound, the nodes that the runtime visits with it, and the assignments and answers for `true` and for `false`. -/
def row (r : Raw 0) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  ((r.nodes, (searchAt r.run 1 r.nodes).nodes), got r r.nodes true, got r r.nodes false)

def cut (r : Raw 0) (budget : Nat) : Bool := (searchAt r.run 1 budget).flags.budgetCut

/-- `let x := (false <|> true <|> true); let y := free; x differs from y`. -/
def tightS : Raw 0 := .bind (.pick false [true, true]) (.bind .free (differs (.var 1) (.var 0)))
/-- REP31's example: an alias, a fixed bit, a draw of three and an unread bit. -/
def looseS : Raw 0 := erase fixedS

/-! ## By the theorem -/

/-- **The count at every positive fuel, with the computed budget.** All that is checked is the source. -/
theorem counts (n : Nat) (v : Bool) :
    apart.ways v = shares (apart.world .top) (occurrences REP31.bit v (searchAt apart.run (n + 1) apart.nodes).answers) ∧
    tightS.ways v = shares (tightS.world .top) (occurrences REP31.bit v (searchAt tightS.run (n + 1) tightS.nodes).answers) ∧
    looseS.ways v = shares (looseS.world .top) (occurrences REP31.bit v (searchAt looseS.run (n + 1) looseS.nodes).answers) :=
  ⟨Raw.count_here (by decide) n v, Raw.count_here (by decide) n v, Raw.count_here (by decide) n v⟩

/-- **Tight.** The search visits every node of the bound, and with one node less it is cut. -/
theorem tight : row apart = ((7, 7), (2, 2), (2, 2)) ∧ row tightS = ((10, 10), (3, 3), (3, 3)) ∧
    cut apart 6 = true ∧ cut tightS 9 = true := by decide +kernel

/-- **Enough isn't least.** Six nodes finish `looseS`, where the bound is 46. For two branches behind a match 18 finish, where
the bound is 94. The counts are right all the same. -/
theorem wasteful : row looseS = ((46, 6), (4, 2), (2, 1)) ∧ cut looseS 6 = false ∧ cut looseS 5 = true ∧
    row (erase inner) = ((94, 18), (24, 5), (24, 5)) ∧ cut (erase inner) 18 = false ∧ cut (erase inner) 17 = true ∧
    row (erase head) = ((18, 18), (24, 5), (24, 5)) := by decide +kernel

/-- So the condition on the budget is enough and not necessary: `looseS` has the right count with six nodes. -/
theorem below_bound : ¬ looseS.nodes ≤ 6 ∧ ∀ v, looseS.ways v = (got looseS 6 v).1 := by decide +kernel

/-! ## Without the conditions -/

/-- The two flags of a run without fuel: the budget was exceeded, a path stopped for want of fuel. -/
def cut0 (r : Raw 0) : Bool × Bool :=
  let f := (searchAt r.run 0 r.nodes).flags
  (f.budgetCut, f.narrowingCut)

/-- **Too few nodes.** Six of the seven nodes of `apart` lose one way of `false`, and the flag tells. -/
theorem too_small : cut apart 6 = true ∧ apart.ways false = 2 ∧ (got apart 6 false).1 = 1 := by decide +kernel

/-- **No fuel.** The budget isn't exceeded, and every path stops at the unknown bit, so no way is counted. The other flag
tells. A program without `free` doesn't need the unit of fuel: `apart` has the right count. -/
theorem no_fuel : cut0 tightS = (false, true) ∧ tightS.ways true = 3 ∧
    (searchAt tightS.run 0 tightS.nodes).answers.length = 0 ∧
    cut0 apart = (false, false) ∧ ∀ v, apart.ways v =
      shares (apart.world .top) (occurrences REP31.bit v (searchAt apart.run 0 apart.nodes).answers) := by decide +kernel

/-- **A result that isn't read**: `let x := free; x`. The budget is enough, and a reader that must say a bit is wrong. The
check on the source refuses the program. -/
theorem not_read : (erase openS).settled = false ∧ row (erase openS) = ((3, 1), (0, 0), (2, 1)) ∧
    (erase openS).ways true = 1 ∧ (erase openS).ways false = 1 := by decide +kernel

/-! ## Places, labels and worlds -/

/-- The place `[5, 2]` of the supply. -/
def place : Names := .at [5, 2]

/-- **At another place and from another first label the count is the same**, by the theorem, for every fuel. -/
theorem elsewhere (n : Nat) (v : Bool) :
    shares (tightS.worldFrom place 3) (occurrences REP31.bit v (searchAt (tightS.runFrom place 3) (n + 1) 10).answers) =
      shares (tightS.world .top) (occurrences REP31.bit v (searchAt tightS.run 1 50).answers) :=
  Raw.count_same (r := tightS) (by decide) place .top 3 0 n 0 (by decide +kernel) (by decide +kernel) v

theorem names : tightS.worldFrom place 3 = [(.prog [3, 5, 2], 3), (.prog [4, 5, 2], 2)] ∧
    tightS.world .top = [(.prog [0], 3), (.prog [1], 2)] ∧ tightS.alternatives = [3, 2] ∧
    (tightS.outcomes nobody).length = 6 := by decide +kernel

/-- **The world must have the names of the run.** Weighed in the world of the root, the answers found from label 3 at the other
place seem to leave every draw open: three answers, each for all six assignments. -/
theorem wrong_world : shares (tightS.world .top)
      (occurrences REP31.bit true (searchAt (tightS.runFrom place 3) 1 10).answers) = 18 ∧
    shares (tightS.worldFrom place 3)
      (occurrences REP31.bit true (searchAt (tightS.runFrom place 3) 1 10).answers) = 3 ∧ tightS.ways true = 3 := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP35.Raw.nodes_alloc' depends on axioms: [propext] -/
#guard_msgs in #print axioms Raw.nodes_alloc
/-- info: 'Cleap.REP35.Raw.size_world' depends on axioms: [propext] -/
#guard_msgs in #print axioms Raw.size_world
/-- info: 'Cleap.REP35.Raw.enough_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.enough_from
/-- info: 'Cleap.REP35.Raw.count_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_from
/-- info: 'Cleap.REP35.Raw.count_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_source
/-- info: 'Cleap.REP35.Raw.count_here' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_here
/-- info: 'Cleap.REP35.Raw.count_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_same
/-- info: 'Cleap.Tests.REP44Count.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts

end Cleap.Tests.REP44Count
