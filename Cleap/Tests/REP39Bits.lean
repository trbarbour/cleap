import Cleap.Bridge.REP39Demand
import Cleap.Tests.REP31Links

/-!
# Cleap.Tests.REP39Bits: a last demand on returned bits, and wrong ways to read them (step REP39)

doc/TASK-LEAN-AFTER-692.md, "REP39"; `Cleap/Bridge/REP39Demand.lean`; doc/reports/REPORT-REP39.md.

1. A returned free bit, two aliases, a guard that fixes the bit, an unused draw and a settled constant: the answers, the
   nodes and the least budget with and without the demand.
2. Controls: an unread value taken for `false`, a demand that asks for `true` only, and one that guesses with a new draw.
3. The premises that are left, each broken on its own: freshness and a budget that sufficed. Without fuel the demand is cut.
-/

namespace Cleap.Tests.REP39Bits

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP39
open Cleap.Tests.REP28Guards Cleap.Tests.REP31Links
open KicsLean (searchAt)

/-- An answer as a client sees it, `none` for an unknown, with its share of the assignments. -/
def view (p : Src 0) (a : KicsLean.Answer Ref) : Option Bool × Nat :=
  (match a.value with
    | .true => some true
    | .false => some false
    | _ => none, share (p.world .top) a.map)

/-- The answers in the order found, the nodes visited, and whether the run was cut. -/
def seen (p : Src 0) (budget : Nat := 60) (n : Nat := 1) : List (Option Bool × Nat) × Nat × Bool :=
  let r := searchAt p.run n budget
  (r.answers.map (view p), r.nodes, r.flags.budgetCut)

def cutAt (p : Src 0) (budget : Nat) : Bool := (searchAt p.run 1 budget).flags.budgetCut

def bothWays (p : Src 0) : Nat × Nat := (p.ways true, p.ways false)

/-! ## The five cases -/

/-- **`let x := free; x`**: one open answer for two assignments becomes two answers for one each. Two more nodes, and with one
node less the run is cut. -/
theorem free_bit : openS.settled = false ∧ bothWays openS = (1, 1) ∧
    seen openS = ([(none, 2)], 1, false) ∧ seen openS.read = ([(some false, 1), (some true, 1)], 3, false) ∧
    cutAt openS 1 = false ∧ cutAt openS.read 3 = false ∧ cutAt openS.read 2 = true := by decide +kernel

/-- `let x := free; let y := free; (x =:= y) &> x`. -/
def aliasS : Src 0 := bits2 (.post (.eq 2 vx vy) vx)

/-- **Two aliases**: the demand asks the representative `y` once, and the equality is still in the path. So each value has one
answer, and not one for each name. -/
theorem two_aliases : bothWays aliasS = (1, 1) ∧ seen aliasS = ([(none, 2)], 2, false) ∧
    seen aliasS.read = ([(some false, 1), (some true, 1)], 4, false) ∧
    (searchAt aliasS.read.run 1 60).answers.map KicsLean.Answer.map =
      [0, 1].map fun k => [(.prog [1], .ctor k 0), (.prog [0], .alias (.prog [1]))] := by decide +kernel

/-- `let x := free; let y := x; match y with | true => x | false => y`: two names in the source for one draw. -/
def sharedS : Src 0 := .bind (.free 0) (.bind (.var 0) (.test (.var 0) (.var 1) (.var 0)))

/-- **Sharing is preserved.** The program reads the bit itself, so the last demand has nothing left to ask. The check on the
source doesn't see that, but the search is the same. -/
theorem shared_bit : sharedS.settled = false ∧ bothWays sharedS = (1, 1) ∧ seen sharedS.read = seen sharedS ∧
    seen sharedS = ([(some false, 1), (some true, 1)], 3, false) := by decide +kernel

/-- `let x := free; (x =:= true) &> x`. -/
def fixedBit : Src 0 := .bind (.free 0) (.post (.eq 1 (.var 0) tt) (.var 0))

/-- **A guard has fixed the bit**: again nothing is left to ask. -/
theorem fixed_bit : fixedBit.settled = false ∧ bothWays fixedBit = (1, 0) ∧ seen fixedBit.read = seen fixedBit ∧
    seen fixedBit = ([(some true, 1)], 2, false) := by decide +kernel

/-- `let x := free; let y := free; x`. -/
def unusedS : Src 0 := bits2 vx

/-- **The demand doesn't ask an unused draw**: each answer still stands for both values of `y`. -/
theorem unused_draw : bothWays unusedS = (2, 2) ∧ seen unusedS = ([(none, 4)], 1, false) ∧
    seen unusedS.read = ([(some false, 2), (some true, 2)], 3, false) := by decide +kernel

/-- **A settled constant**: the whole result is the same, for every fuel above 0 and every budget. By the theorem. -/
theorem constant (b : Bool) (n budget : Nat) :
    searchAt (Src.lit b : Src 0).read.run (n + 1) budget = searchAt (Src.lit b : Src 0).run (n + 1) budget :=
  Src.read_same rfl n budget

/-- **By the theorem**: the count of the free bit, for each value. -/
theorem free_count (v : Bool) : openS.ways v = (found (openS.world .top) openS.read 1 3 v).1 :=
  Src.count_read (by decide) (by decide +kernel) v

/-! ## The trace -/

/-- `let x := free; x <|> true`. -/
def mixedS : Src 0 := .bind (.free 0) (.or 1 (.var 0) tt)

/-- **The order of the answers can change.** The open answer came first. Its halves lie one level deeper, so they come after
`true`. The theorem therefore says "up to the order". The numbers are its numbers: one open answer, two more nodes. -/
theorem order : seen mixedS = ([(none, 2), (some true, 2)], 3, false) ∧
    seen mixedS.read = ([(some true, 2), (some false, 1), (some true, 1)], 5, false) ∧
    ((searchAt mixedS.run 1 60).answers.flatMap halves).map (view mixedS) =
      [(some false, 1), (some true, 1), (some true, 2)] ∧
    cutAt mixedS 3 = false ∧ cutAt mixedS 2 = true ∧ cutAt mixedS.read 5 = false ∧ cutAt mixedS.read 4 = true ∧
    bothWays mixedS = (3, 1) := by decide +kernel

/-- **Splitting afterwards needs only the budget of `p`**: three nodes give the count that the demand needs five for. -/
theorem split_after (v : Bool) : mixedS.ways v = shares (mixedS.world .top)
    (occurrences REP31.bit v ((searchAt mixedS.run 1 3).answers.flatMap halves)) :=
  Src.ways_halves (by decide) 0 (by decide +kernel) v

/-! ## Wrong ways to read a bit -/

/-- **An unread value taken for `false`.** `false` gets the share that `true` should have, and the total is right, so a check of
the total sees nothing. The numbers are those of `Src.misread`. -/
theorem wrong_reader : found (openS.world .top) openS 1 60 true = (0, 0) ∧ found (openS.world .top) openS 1 60 false = (2, 1) ∧
    missed (openS.world .top) (searchAt openS.run 1 60).answers = 1 ∧ bothWays openS = (1, 1) ∧
    (found (mixedS.world .top) mixedS 1 60 true).1 = 2 ∧ (found (mixedS.world .top) mixedS 1 60 false).1 = 2 ∧
    missed (mixedS.world .top) (searchAt mixedS.run 1 60).answers = 1 ∧ bothWays mixedS = (3, 1) := by decide +kernel

/-- **`p =:= true` is a demand too, but it isn't one for a bit**: its result is read, and the ways to `false` have become
failures. -/
theorem only_true : (Src.eq 7 openS tt).settled = true ∧ bothWays (.eq 7 openS tt) = (1, 0) ∧
    seen (.eq 7 openS tt) = ([(some true, 1)], 2, false) := by decide +kernel

/-- **A demand that guesses with a new draw** gives the same ways and answers here, but the world has four assignments instead
of two, half of them wrong guesses, and the search visits five nodes instead of three. On a constant it still asks. -/
theorem guessed : bothWays (openS.guess 7 8 9) = (1, 1) ∧
    seen (openS.guess 7 8 9) = ([(some true, 1), (some false, 1)], 5, false) ∧
    size ((openS.guess 7 8 9).world .top) = 4 ∧ size (openS.read.world .top) = 2 ∧
    ((openS.guess 7 8 9).outcomes nobody).countP Option.isNone = 2 ∧ (openS.read.outcomes nobody).countP Option.isNone = 0 ∧
    seen (Src.guess 7 8 9 tt) = ([(some true, 1)], 3, false) ∧ seen (Src.read tt : Src 0) = ([(some true, 1)], 1, false) := by
  decide +kernel

/-- The new draw needs a new label. With the label of the bit itself, the guess is right or wrong together with the bit: here
every guess is wrong and no answer is left, where each value has one way. -/
theorem guess_reused : ¬ (openS.guess 0 8 9).Fresh ∧ bothWays (openS.guess 0 8 9) = (1, 1) ∧
    (seen (openS.guess 0 8 9)).1 = [] ∧ openS.read.Fresh := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide⟩

/-! ## The premises that are left -/

/-- Two draws with one label: `let x := free; let y := free; (x =:= true) &> y`. -/
def twinS : Src 0 := .bind (.free 0) (.bind (.free 0) (.post (.eq 2 vx tt) vy))

/-- **Freshness.** The demand doesn't repair a label used twice. The source gives `false` once, and the search never does. -/
theorem not_fresh : ¬ twinS.Fresh ∧ ¬ twinS.read.Fresh ∧ bothWays twinS = (1, 1) ∧
    seen twinS.read 60 = ([(some true, 1)], 2, false) ∧
    seen (Src.read (bits2 (.post (.eq 2 vx tt) vy))) 60 = ([(some false, 1), (some true, 1)], 4, false) := by
  refine ⟨by decide, by decide, by decide +kernel⟩

/-- **The budget.** With two nodes the path for `true` still waits, and the count is short. `budgetCut` tells. -/
theorem too_few : seen openS.read 2 = ([(some false, 1)], 2, true) ∧ found (openS.world .top) openS.read 1 2 true = (0, 0) ∧
    openS.ways true = 1 := by decide +kernel

/-- **Fuel.** The demand is a match, so it needs one unit. Without fuel the open answer is lost, where the program alone still
gives it. -/
theorem no_fuel : seen openS 60 0 = ([(none, 2)], 1, false) ∧ seen openS.read 60 0 = ([], 3, false) ∧
    (searchAt openS.read.run 0 60).flags.narrowingCut = true := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP39.probe_read' depends on axioms: [propext] -/
#guard_msgs in #print axioms probe_read
/-- info: 'Cleap.REP39.probe_choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms probe_choose
/-- info: 'Cleap.REP39.searchAt_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms searchAt_runs
/-- info: 'Cleap.REP31.Src.read_settled' does not depend on any axioms -/
#guard_msgs in #print axioms Src.read_settled
/-- info: 'Cleap.REP31.Src.read_outcomes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Src.read_outcomes
/-- info: 'Cleap.REP31.Src.count_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.count_read
/-- info: 'Cleap.REP31.Src.read_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.read_same
/-- info: 'Cleap.REP31.Src.read_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.read_trace
/-- info: 'Cleap.REP31.Src.ways_halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.ways_halves
/-- info: 'Cleap.REP31.Src.misread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.misread
/-- info: 'Cleap.REP31.Src.guess_ways' depends on axioms: [propext] -/
#guard_msgs in #print axioms Src.guess_ways

end Cleap.Tests.REP39Bits
