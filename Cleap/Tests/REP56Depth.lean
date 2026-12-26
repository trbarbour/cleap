import Cleap.Bridge.REP56Nested

/-!
# Cleap.Tests.REP56Depth: node bounds of programs with calls (step REP56)

doc/TASK-LEAN-AFTER-754.md, "REP56"; `Cleap/Bridge/REP56Nested.lean`; doc/reports/REPORT-REP56.md.

1. One call that is shared against two calls, a call in a dead branch, one that nobody reads, and nested calls.
2. The first label after a call, and a call that hands back the wrong one.
3. A run that isn't cut and has a wrong count.
4. The same bound for the names of step REP40.
-/

namespace Cleap.Tests.REP56Depth

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35 Cleap.REP56
open KicsLean (searchAt Program)

variable {m Γ : Nat}

def yes : Body m Γ := .lit true
def no : Body m Γ := .lit false
/-- `a` and `b` differ. -/
def differs (a b : Body m Γ) : Body m Γ := .test a (.test b no yes) (.test b yes no)

/-- `coin := false <|> true`. -/
def coin : Body m 0 := .or no yes
/-- `let x := f; let y := f; x differs from y`. -/
def twice (f : Fin m) : Body m 0 := .bind (.call f) (.bind (.call f) (differs (.var 1) (.var 0)))
/-- `let x := f; let y := x; x differs from y`. -/
def once (f : Fin m) : Body m 0 := .bind (.call f) (.bind (.var 0) (differs (.var 1) (.var 0)))

/-- Definition 0 is `coin`. Definition 1 calls it twice, and definition 2 calls definition 1 twice. -/
def one : Defs 1 := .snoc .nil coin
def two : Defs 2 := .snoc one (twice 0)
def three : Defs 3 := .snoc two (twice 1)

/-- The bound, and the nodes that the search visits with it. -/
def costs (ds : Defs m) (p : Body m 0) : Nat × Nat := (p.nodes ds, (searchAt (p.run ds) 1 (p.nodes ds)).nodes)

/-- The ways of `v`, and what the search finds with the bound as its budget. -/
def counts (ds : Defs m) (p : Body m 0) (v : Bool) : Nat × Nat :=
  (p.ways ds v,
    shares ((p.flat ds).world .top) (occurrences REP31.bit v (searchAt (p.run ds) 1 (p.nodes ds)).answers))

def cut (ds : Defs m) (p : Body m 0) (budget : Nat) : Bool := (searchAt (p.run ds) 1 budget).flags.budgetCut

/-! ## The bound -/

/-- **One call that is shared, and two calls.** Shared: one draw, 3 nodes, and a bit never differs from itself. Two calls: two
draws, 7 nodes, and they differ in 2 of 4 ways. Both bounds are tight. -/
theorem shared_two : costs one (once 0) = (3, 3) ∧ counts one (once 0) true = (0, 0) ∧ counts one (once 0) false = (2, 2) ∧
    costs one (twice 0) = (7, 7) ∧ counts one (twice 0) true = (2, 2) ∧ counts one (twice 0) false = (2, 2) ∧
    cut one (once 0) 2 = true ∧ cut one (twice 0) 6 = true := by decide +kernel

/-- `match true with | true => true | false => coin`, and `let x := coin; true`. -/
def dead : Body 1 0 := .test yes yes (.call 0)
def unused : Body 1 0 := .bind (.call 0) yes

/-- **A call in a dead branch, and one that nobody reads**: the bound charges the draw, and the search doesn't make it. Its two
ways are counted in the source and in the world. -/
theorem not_run : costs one dead = (3, 1) ∧ counts one dead true = (2, 2) ∧
    costs one unused = (3, 1) ∧ counts one unused true = (2, 2) := by decide +kernel

/-- **Nested calls.** Each level calls the one below twice, so the number of draws doubles, and the bound is about squared:
7, 31 and 511. It is tight while all draws are read. -/
theorem levels : costs two (.call 1) = (7, 7) ∧ costs two (twice 1) = (31, 31) ∧ costs three (.call 2) = (31, 31) ∧
    (twice 2).nodes three = 511 ∧ counts two (twice 1) true = (8, 8) ∧ cut two (twice 1) 30 = true := by decide +kernel

/-- **A call at the head keeps the better sum**: alternatives inside the definition are added up. `7 + 7 + 1` nodes, where all
five draws on one path would need 63. -/
theorem at_head : ((.or (.call 1) (.call 1) : Body 2 0).nodes two) = 15 ∧
    costs two (.or (.call 1) (.call 1)) = (15, 15) ∧
    REP36.most ((Body.flat two (.or (.call 1) (.call 1))).alternatives) = 63 := by decide +kernel

/-- **By the theorems**, at every place, first label and fuel: the budget of 31 is enough, and with positive fuel it gives the
count. -/
theorem every_run (ι : Names) (k n : Nat) (v : Bool) :
    (searchAt ((twice 1).runFrom two ι k) n 31).flags.budgetCut = false ∧
    (twice 1).ways two v = shares (((twice 1).flat two).worldFrom ι k)
      (occurrences REP31.bit v (searchAt ((twice 1).runFrom two ι k) (n + 1) 31).answers) :=
  ⟨Body.enough two _ ι k n (by decide +kernel), Body.count two _ ι k n (by decide) (by decide +kernel) v⟩

/-! ## The first label after a call -/

/-- `let x := f; let y := free; x differs from y`. -/
def after (f : Fin m) : Body m 0 := .bind (.call f) (.bind .free (differs (.var 1) (.var 0)))

/-- `same := let x := free; x =:= true`: a draw and an equality, so two labels. -/
def guarded : Defs 1 := .snoc .nil (.bind .free (.eq (.var 0) yes))

/-- **The next draw gets the first label after the call**: 1 after `coin`, 2 after definition 1, which draws twice, and also 2
after `guarded`, whose equality uses a label. -/
theorem next_label : ((after 0).flat one).world .top = [(.prog [0], 2), (.prog [1], 2)] ∧
    ((after 1).flat two).world .top = [(.prog [0], 2), (.prog [1], 2), (.prog [2], 2)] ∧
    ((after 0).flat guarded).world .top = [(.prog [0], 2), (.prog [2], 2)] := by decide +kernel

/-- By the theorem, for every fuel and name. -/
theorem next_after (ι : Names) (n k : Nat) :
    ((.call 1 : Body 2 0).trans ι n (two.trans ι n) nobody k).2 = k + 2 := Body.call_next two ι n k 1 nobody

/-- **The wrong way**: a call that hands back the label where it began. -/
def stuck (ds : Defs m) (p : Body m 0) : Program KicsLean.Bool.L := fun n _ =>
  (p.trans .top n (fun f k => ((ds.trans .top n f k).1, k)) nobody 0).1

/-- **Then the next draw is the call's own draw**, and `x` never differs from `y`. The run isn't cut, and the count is wrong:
0 where 2 ways are right. So a clear flag says nothing about labels. -/
theorem wrong_label : counts one (after 0) true = (2, 2) ∧
    (searchAt (stuck one (after 0)) 1 7).flags.budgetCut = false ∧
    shares (((after 0).flat one).world .top) (occurrences REP31.bit true (searchAt (stuck one (after 0)) 1 7).answers) = 0 := by
  decide +kernel

/-! ## No cut, and still no count -/

/-- `unknown := let x := free; x`, called once. -/
def unknown : Defs 1 := .snoc .nil (.bind .free (.var 0))

/-- **A definition with an unread result.** The bound is enough, and the count is wrong for both values. The check sees it. -/
theorem unread : cut unknown (.call 0) ((.call 0 : Body 1 0).nodes unknown) = false ∧
    (.call 0 : Body 1 0).settled unknown = false ∧ counts unknown (.call 0) true = (1, 0) ∧
    counts unknown (.call 0) false = (1, 2) := by decide +kernel

/-- **No fuel.** The budget isn't exceeded, a path is cut by fuel, and both ways are missing. -/
theorem no_fuel : (searchAt ((after 0).run one) 0 7).flags.budgetCut = false ∧
    (searchAt ((after 0).run one) 0 7).flags.narrowingCut = true ∧ (searchAt ((after 0).run one) 0 7).answers.length = 0 ∧
    (after 0).ways one true = 2 := by decide +kernel

/-! ## The names of step REP40 -/

open Cleap.REP40 in
/-- **REP40's two programs**, with a draw `k` of the call at `c` named `k :: c :: s`: the bounds are 7 and 3 again, and they are
enough at every fuel. -/
theorem call_names (n : Nat) : let d : Src 0 := .or 0 (.lit false) (.lit true)
    ((Call.twice 0 1 Call.differ).nodes d, (Call.once 0 Call.differ).nodes d) = (7, 3) ∧
    (searchAt ((Call.twice 0 1 Call.differ).run d) n 7).flags.budgetCut = false ∧
    (searchAt ((Call.once 0 Call.differ).run d) n 3).flags.budgetCut = false :=
  ⟨by decide +kernel, Call.enough (by decide) n (by decide +kernel), Call.enough (by decide) n (by decide +kernel)⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP56.Body.nodes_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.nodes_flat
/-- info: 'Cleap.REP56.Body.next_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.next_eq
/-- info: 'Cleap.REP56.Body.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.enough
/-- info: 'Cleap.REP56.Body.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.count
/-- info: 'Cleap.REP40.Call.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP40.Call.enough
/-- info: 'Cleap.REP40.Call.count_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP40.Call.count_nodes

end Cleap.Tests.REP56Depth
