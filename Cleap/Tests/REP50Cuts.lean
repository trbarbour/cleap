import Cleap.Bridge.REP50Bounds
import Cleap.Tests.REP35Supply
import Cleap.Tests.REP36Nodes

/-!
# Cleap.Tests.REP50Cuts: bounds on a count at every node budget (step REP50)

doc/TASK-LEAN-AFTER-726.md, "REP50"; `Cleap/Bridge/REP50Bounds.lean`; doc/reports/REPORT-REP50.md.

1. All budgets from zero to a finished run: a cut between two children, an alias, refused guards.
2. Where more budget doesn't help yet, and that the bounds can't be better.
3. What the runtime's reply forgets.
4. Broken uses: no fuel, an unread result, one label for two draws, and bounds of two rounds added.
-/

namespace Cleap.Tests.REP50Cuts

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP36 Cleap.REP50
open Cleap.Tests.REP31Links Cleap.Tests.REP36Nodes
open KicsLean (searchAt Supply Result)

/-- The lower and the upper bound for `v`, at the budgets below `m`. -/
def table (p : Src 0) (v : Bool) (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun b => let i := p.between 1 b v; (i.low, i.high)

/-- The same from the runtime's reply. -/
def replies (p : Src 0) (v : Bool) (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun b => let i := replied (p.world .top) Cleap.REP31.bit (searchAt p.run 1 b) v; (i.low, i.high)

/-! ## All budgets -/

/-- `let x := free; match x with | true => true | false => false`. -/
def one : Src 0 := .test (.free 0) tt ff

/-- **A cut between two children.** With two nodes the search has seen the child `false` and not the child `true`: one way of
`false` is certain, and the other way is open. With zero nodes nothing is known but the number of ways. -/
theorem children : table one true 4 = [(0, 2), (0, 2), (0, 1), (1, 1)] ∧
    table one false 4 = [(0, 2), (0, 2), (1, 2), (1, 1)] ∧ one.ways true = 1 ∧ one.ways false = 1 := by decide +kernel

/-- **An alias.** `x =:= y` keeps two of four ways, and one node shows it: the upper bound halves before there is any answer. -/
theorem alias : table sameS true 3 = [(0, 4), (0, 2), (2, 2)] ∧ table sameS false 3 = [(0, 4), (0, 2), (0, 0)] ∧
    sameS.ways true = 2 ∧ sameS.ways false = 0 := by decide +kernel

/-- **A refused guard.** `x =:= y`, `x =:= false` and `y =:= true`: each posted equality halves the upper bound, and the
refused one brings it to zero. The reply can't tell until the end. -/
theorem refused : table neverS true 4 = [(0, 4), (0, 2), (0, 1), (0, 0)] ∧
    replies neverS true 4 = [(0, 4), (0, 4), (0, 4), (0, 0)] ∧ neverS.ways true = 0 ∧ neverS.ways false = 0 := by
  decide +kernel

/-- **REP31's example**, with an alias, a fixed bit, a draw of three and an unread bit. The run ends after 6 nodes, where the
sufficient bound is 46. -/
theorem mixed : table fixedS true 7 = [(0, 24), (0, 12), (0, 6), (0, 6), (0, 4), (2, 4), (4, 4)] ∧
    table fixedS false 7 = [(0, 24), (0, 12), (0, 6), (0, 6), (2, 6), (2, 4), (2, 2)] ∧
    replies fixedS true 7 = [(0, 24), (0, 24), (0, 24), (0, 24), (0, 22), (2, 22), (4, 4)] ∧
    fixedS.ways true = 4 ∧ fixedS.ways false = 2 ∧ nodes fixedS = 46 := by decide +kernel

/-- **By the theorems**: the ways lie between the bounds at every budget and every positive fuel, and with 46 nodes the bounds
are the ways. -/
theorem always_between (n budget : Nat) (v : Bool) :
    ((fixedS.between (n + 1) budget v).low ≤ fixedS.ways v ∧ fixedS.ways v ≤ (fixedS.between (n + 1) budget v).high) ∧
    fixedS.between (n + 1) (46 + budget) v = ⟨fixedS.ways v, fixedS.ways v⟩ :=
  ⟨Src.ways_between (by decide) (by decide) n budget v,
    Src.between_exact (by decide) (by decide) n (Nat.le_trans (by decide +kernel) (Nat.le_add_right 46 budget)) v⟩

/-- A program without labels. -/
theorem without_labels (n budget : Nat) (v : Bool) :
    (REP35Supply.apart.between (n + 1) budget v).low ≤ REP35Supply.apart.ways v ∧
    REP35Supply.apart.ways v ≤ (REP35Supply.apart.between (n + 1) budget v).high :=
  Cleap.REP35.Raw.ways_between (by decide) n budget v

/-! ## Where more budget doesn't help yet -/

/-- **The search is breadth first, so its answers come late.** Three unknown bits, all read, then `true`. The run needs 15
nodes. The first 7 are choices and move nothing. Then each node gives one way. -/
theorem late : table (three tt) true 16 = [(0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8),
    (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (8, 8)] := by decide +kernel

/-- `true` and `false`, each after a look at one unknown bit. -/
def yes : Src 0 := .test (.free 0) tt tt
def no : Src 0 := .test (.free 0) ff ff

/-- **The bounds can't be better** without looking further: after one node these two have the same account, and their ways are
the two ends. -/
theorem both_ends : yes.between 1 1 true = ⟨0, 2⟩ ∧ no.between 1 1 true = ⟨0, 2⟩ ∧ yes.world .top = no.world .top ∧
    (round (yes.lift .top 1 nobody) 1).2 = (round (no.lift .top 1 nobody) 1).2 ∧ yes.ways true = 2 ∧ no.ways true = 0 := by
  decide +kernel

/-! ## What the reply forgets -/

/-- `let x := free; let y := free; match x with | true => true | false => true`. -/
def full : Src 0 := bits2 (.test vx tt tt)

theorem same_reply : searchAt full.run 1 1 = searchAt sameS.run 1 1 ∧ full.world .top = sameS.world .top := ⟨rfl, rfl⟩

/-- **The reply forgets how much is waiting.** Take any rule that gives an upper bound from the world and the runtime's reply,
and that is right for every program. For `sameS` after one node it says at least 4. The account says 2, which is the number of
ways. The reason is `full`, with the same world and reply and 4 ways. -/
theorem forgotten (rule : World → Result KicsLean.Bool.L → Nat)
    (right : ∀ p : Src 0, p.Fresh → p.settled = true → ∀ b, p.ways true ≤ rule (p.world .top) (searchAt p.run 1 b)) :
    4 ≤ rule (sameS.world .top) (searchAt sameS.run 1 1) ∧ (sameS.between 1 1 true).high = 2 ∧ sameS.ways true = 2 := by
  refine ⟨?_, by decide +kernel⟩
  have h := right full (by decide) (by decide) 1
  rw [same_reply.1, same_reply.2] at h
  exact Nat.le_trans (by decide +kernel) h

/-! ## Broken uses -/

/-- **No fuel.** A path that fuel cut doesn't wait. The bounds meet at 0, and the source has 2 ways. They are bounds for the
program at that fuel, and only positive fuel makes that the source. -/
theorem no_fuel : (bits2 differ).between 0 7 true = ⟨0, 0⟩ ∧ (bits2 differ).ways true = 2 ∧
    (searchAt (bits2 differ).run 0 7).flags.narrowingCut = true := by decide +kernel

/-- **An unread result.** `let x := free; x` has one way for each bit, and the bounds meet at 0 for `true`. -/
theorem unread : openS.settled = false ∧ openS.between 1 1 true = ⟨0, 0⟩ ∧ openS.ways true = 1 := by decide +kernel

/-- **One label for two draws.** The two bits never differ in the search, and they do in two ways of the source. -/
theorem one_label : ¬ reused.Fresh ∧ reused.between 1 7 true = ⟨0, 0⟩ ∧ reused.ways true = 2 := by decide +kernel

/-- **Rounds must not be added.** Two rounds of `one` find the same way twice. The later round alone is right. -/
theorem not_added : (one.between 1 3 false).low + (one.between 2 3 false).low = 2 ∧ one.ways false = 1 ∧
    one.between 2 3 false = ⟨1, 1⟩ := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP50.round_succ' depends on axioms: [propext] -/
#guard_msgs in #print axioms round_succ
/-- info: 'Cleap.REP50.valued_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms valued_between
/-- info: 'Cleap.REP50.split_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split_same
/-- info: 'Cleap.REP50.nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nested
/-- info: 'Cleap.REP50.between_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms between_reply
/-- info: 'Cleap.REP31.Src.ways_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.ways_between
/-- info: 'Cleap.REP31.Src.between_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.between_nested
/-- info: 'Cleap.REP31.Src.between_replied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.between_replied
/-- info: 'Cleap.REP31.Src.between_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.between_exact
/-- info: 'Cleap.REP31.Src.between_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Src.between_closed
/-- info: 'Cleap.REP35.Raw.ways_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP35.Raw.ways_between
/-- info: 'Cleap.Tests.REP50Cuts.forgotten' depends on axioms: [propext] -/
#guard_msgs in #print axioms forgotten

end Cleap.Tests.REP50Cuts
