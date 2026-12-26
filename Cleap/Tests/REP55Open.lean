import Cleap.Bridge.REP55Read
import Cleap.Tests.REP35Supply
import Cleap.Tests.REP39Bits

/-!
# Cleap.Tests.REP55Open: counts of programs with unread results, from the source (step REP55)

doc/TASK-LEAN-AFTER-754.md, "REP55"; `Cleap/Bridge/REP55Read.lean`; doc/reports/REPORT-REP55.md.

1. Programs with an unread result: the bound before and after the demand, the nodes, and the count.
2. What changes for a client: the number of answers, their order and the least budget. The ways stay.
3. No fuel, too few nodes, another place in the supply, and a world with the wrong names.
-/

namespace Cleap.Tests.REP55Open

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35 Cleap.REP39
open Cleap.Tests.REP35Supply
open KicsLean (searchAt)

/-- The bound of `r`, the bound of `r.read`, and the nodes that the search visits without and with the demand. -/
def costs (r : Raw 0) : (Nat × Nat) × (Nat × Nat) :=
  ((r.nodes, r.read.nodes), ((searchAt r.run 1 r.nodes).nodes, (searchAt r.read.run 1 r.nodes).nodes))

/-- For `v`: the ways of the source, then the shares and the number of answers without and with the demand. -/
def counts (r : Raw 0) (v : Bool) : Nat × (Nat × Nat) × (Nat × Nat) :=
  let of := fun l => let l := occurrences REP31.bit v l; (shares (r.world .top) l, l.length)
  (r.ways v, of (searchAt r.run 1 r.nodes).answers, of (searchAt r.read.run 1 r.nodes).answers)

def cut (r : Raw 0) (budget : Nat) : Bool := (searchAt r.run 1 budget).flags.budgetCut

/-- `let x := free; x`. -/
def openR : Raw 0 := .bind .free (.var 0)
/-- Two of them as alternatives. -/
def twoOpen : Raw 0 := .or openR openR
/-- `let x := free; let y := free; (x =:= y) &> x`. -/
def aliasR : Raw 0 := erase REP39Bits.aliasS
/-- `let x := free; x <|> true`. -/
def mixedR : Raw 0 := erase REP39Bits.mixedS

/-! ## From the source alone -/

/-- **By the theorem**: no check on the source, every positive fuel, every budget from the bound on. -/
theorem all_counts (n extra : Nat) (v : Bool) :
    openR.ways v = shares (openR.world .top) (occurrences REP31.bit v (searchAt openR.read.run (n + 1) (3 + extra)).answers) ∧
    twoOpen.ways v =
      shares (twoOpen.world .top) (occurrences REP31.bit v (searchAt twoOpen.read.run (n + 1) (7 + extra)).answers) ∧
    aliasR.ways v = shares (aliasR.world .top) (occurrences REP31.bit v (searchAt aliasR.read.run (n + 1) (7 + extra)).answers) :=
  ⟨Raw.count_read _ n (Nat.le_trans (by decide +kernel) (Nat.le_add_right 3 extra)) v,
    Raw.count_read _ n (Nat.le_trans (by decide +kernel) (Nat.le_add_right 7 extra)) v,
    Raw.count_read _ n (Nat.le_trans (by decide +kernel) (Nat.le_add_right 7 extra)) v⟩

/-- **The old bound is enough, and here it is tight.** Without the demand `openR` needs one node and `twoOpen` three. With it they
need 3 and 7, which are the bounds of the programs before the change. REP44's bound for the changed `twoOpen` is 15. -/
theorem old_bound : costs openR = ((3, 3), (1, 3)) ∧ costs twoOpen = ((7, 15), (3, 7)) ∧
    cut openR.read 2 = true ∧ cut twoOpen.read 6 = true ∧
    openR.settled = false ∧ twoOpen.settled = false := by decide +kernel

/-- **An old budget that was observed isn't enough**: three nodes finish `twoOpen`, and cut it after the change. -/
theorem old_run : cut twoOpen 3 = false ∧ cut twoOpen.read 3 = true := by decide +kernel

/-! ## What changes, and what doesn't -/

/-- **The number of answers changes, the ways don't.** One open answer of `openR` stands for both bits, and a reader that must
say a bit says `false` twice. After the demand each bit has one answer. -/
theorem multiplicity : counts openR true = (1, (0, 0), (1, 1)) ∧ counts openR false = (1, (2, 1), (1, 1)) ∧
    (searchAt openR.run 1 3).answers.length = 1 ∧ (searchAt openR.read.run 1 3).answers.length = 2 ∧
    openR.read.outcomes nobody = openR.outcomes nobody := by decide +kernel

/-- **An alias**: `x` and `y` are one bit, and the demand asks it once. -/
theorem alias : costs aliasR = ((7, 7), (2, 4)) ∧ counts aliasR true = (1, (0, 0), (1, 1)) ∧
    counts aliasR false = (1, (2, 1), (1, 1)) := by decide +kernel

/-- One open answer and one that is read: three ways of `true`, one of `false`. -/
theorem mixed : costs mixedR = ((7, 7), (3, 5)) ∧ counts mixedR true = (3, (2, 1), (3, 2)) ∧
    counts mixedR false = (1, (2, 1), (1, 1)) := by decide +kernel

/-- **A result that was read already**: nothing changes. -/
theorem read_before : apart.settled = true ∧ costs apart = ((7, 7), (7, 7)) ∧ counts apart true = (2, (2, 2), (2, 2)) := by
  decide +kernel

/-- **Splitting afterwards**, by the theorem: the program as it is, at every positive fuel. -/
theorem split_after (n : Nat) (v : Bool) : twoOpen.ways v =
    shares (twoOpen.world .top) (occurrences REP31.bit v ((searchAt twoOpen.run (n + 1) 7).answers.flatMap halves)) :=
  Raw.count_halves _ n (by decide +kernel) v

/-! ## Broken uses -/

/-- **No fuel.** The demand itself needs a unit of fuel. Without it the path is cut and no way is counted, where the unchanged
program has its open answer. The budget isn't exceeded. -/
theorem no_fuel : (searchAt openR.read.run 0 3).answers.length = 0 ∧ (searchAt openR.read.run 0 3).flags.narrowingCut = true ∧
    (searchAt openR.read.run 0 3).flags.budgetCut = false ∧ (searchAt openR.run 0 3).answers.length = 1 := by decide +kernel

/-- **Too few nodes**: with 6 of 7 the search misses one answer, which stands for two of the four ways of `true`. -/
theorem too_few : twoOpen.ways true = 4 ∧
    shares (twoOpen.world .top) (occurrences REP31.bit true (searchAt twoOpen.read.run 1 6).answers) = 2 := by decide +kernel

/-- The place `[5, 2]` of the supply. -/
def place : Names := .at [5, 2]

/-- **At another place and from another first label**, by the theorem, with the world of the unchanged program there. -/
theorem elsewhere (n : Nat) (v : Bool) : openR.ways v =
    shares (openR.worldFrom place 3) (occurrences REP31.bit v (searchAt (openR.read.runFrom place 3) (n + 1) 3).answers) :=
  Raw.count_read_from place 3 _ n (by decide +kernel) v

/-- **The world must have the names of the run.** In the world of the root the answer from the other place seems to leave the
draw open, and one way counts as two. -/
theorem wrong_world : openR.worldFrom place 3 = [(.prog [3, 5, 2], 2)] ∧ openR.world .top = [(.prog [0], 2)] ∧
    shares (openR.world .top) (occurrences REP31.bit true (searchAt (openR.read.runFrom place 3) 1 3).answers) = 2 ∧
    openR.ways true = 1 := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP35.Raw.read_outcomes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Raw.read_outcomes
/-- info: 'Cleap.REP35.Raw.inner_run' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Raw.inner_run
/-- info: 'Cleap.REP35.Raw.enough_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.enough_read
/-- info: 'Cleap.REP35.Raw.nodes_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.nodes_read
/-- info: 'Cleap.REP35.Raw.count_read_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_read_from
/-- info: 'Cleap.REP35.Raw.count_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_read
/-- info: 'Cleap.REP35.Raw.count_halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.count_halves
/-- info: 'Cleap.REP35.Raw.opens_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Raw.opens_nodes

end Cleap.Tests.REP55Open
