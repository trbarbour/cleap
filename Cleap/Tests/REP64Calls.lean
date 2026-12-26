import Cleap.Bridge.REP64Read
import Cleap.Tests.REP56Depth

/-!
# Cleap.Tests.REP64Calls: counts of programs with calls whose results nobody reads (step REP64)

doc/TASK-LEAN-AFTER-811.md, "REP64"; `Cleap/Bridge/REP64Read.lean`; doc/reports/REPORT-REP64.md.

1. An unread callee result, a dead call, a shared result used twice, two executions of one definition, and nested calls.
2. The same for the names of step REP40.
3. No fuel, too few nodes, a demand at the wrong place, one place for two calls, and a world with the wrong names.
-/

namespace Cleap.Tests.REP64Calls

open Cleap.REP24 Cleap.REP28 Cleap.REP31 Cleap.REP35 Cleap.REP39 Cleap.REP40 Cleap.REP56
open Cleap.Tests.REP56Depth (yes no unknown)
open KicsLean (searchAt)

variable {m Γ : Nat}

/-- The bound of `p`, that of `p.read`, and the nodes that the search visits without and with the demand. -/
def costs (ds : Defs m) (p : Body m 0) : (Nat × Nat) × (Nat × Nat) :=
  ((p.nodes ds, p.read.nodes ds),
    ((searchAt (p.run ds) 1 (p.nodes ds)).nodes, (searchAt (p.read.run ds) 1 (p.nodes ds)).nodes))

/-- For `v`: the ways of the source, then the shares without and with the demand. -/
def counts (ds : Defs m) (p : Body m 0) (v : Bool) : Nat × Nat × Nat :=
  let of := fun l => shares ((p.flat ds).world .top) (occurrences bit v l)
  (p.ways ds v, of (searchAt (p.run ds) 1 (p.nodes ds)).answers, of (searchAt (p.read.run ds) 1 (p.nodes ds)).answers)

def cut (ds : Defs m) (p : Body m 0) (budget : Nat) : Bool := (searchAt (p.run ds) 1 budget).flags.budgetCut

/-! ## The programs

The one definition is step REP56's `unknown := let x := free; x`. Nobody reads its result. -/

/-- `match a with | true => b | false => false`. If `a` is true, nobody reads `b`. -/
def both (a b : Body m Γ) : Body m Γ := .test a b no

/-- `let x := f; let y := x; x and y`. -/
def once (f : Fin m) : Body m 0 := .bind (.call f) (.bind (.var 0) (both (.var 1) (.var 0)))
/-- `let x := f; let y := f; x and y`. -/
def twice (f : Fin m) : Body m 0 := .bind (.call f) (.bind (.call f) (both (.var 1) (.var 0)))
/-- `match true with | true => free | false => f`, and `let x := f; let y := f; y`. -/
def dead (f : Fin m) : Body m 0 := .test yes .free (.call f)
def dropped (f : Fin m) : Body m 0 := .bind (.call f) (.call f)
/-- Alternatives at the head, each with a call. -/
def heads (f : Fin m) : Body m 0 := .or (.call f) (.call f)

/-- Definition 1 is `twice` of `unknown`. -/
def nest : Defs 2 := .snoc unknown (twice 0)

/-! ## The counts -/

/-- **An unread result of a definition.** Without the demand `true` has no answer and `false` takes both ways. -/
theorem callee : (.call 0 : Body 1 0).settled unknown = false ∧ costs unknown (.call 0) = ((3, 3), (1, 3)) ∧
    counts unknown (.call 0) true = (1, 0, 1) ∧ counts unknown (.call 0) false = (1, 2, 1) := by decide +kernel

/-- **A result that is shared, and two executions.** Shared: one draw, and `x and x` is `x`. Two executions: two draws, and `true`
has 1 way of 4. The old bound is tight for both with the demand. -/
theorem shared_two : costs unknown (once 0) = ((3, 3), (3, 3)) ∧ counts unknown (once 0) true = (1, 1, 1) ∧
    costs unknown (twice 0) = ((7, 7), (3, 5)) ∧ counts unknown (twice 0) true = (1, 0, 1) ∧
    counts unknown (twice 0) false = (3, 4, 3) := by decide +kernel

/-- **A call in a dead branch, and a call that nobody reads.** Their draws count in the source and in the world, and the search
visits neither. -/
theorem dead_calls : costs unknown (dead 0) = ((7, 7), (1, 3)) ∧ counts unknown (dead 0) true = (2, 0, 2) ∧
    costs unknown (dropped 0) = ((7, 7), (1, 3)) ∧ counts unknown (dropped 0) true = (2, 0, 2) := by decide +kernel

/-- **Alternatives at the head**: the bound of the changed text is 15, and that of the old one is enough and tight. -/
theorem head_calls : costs unknown (heads 0) = ((7, 15), (3, 7)) ∧ counts unknown (heads 0) true = (4, 0, 4) ∧
    cut unknown (heads 0).read 6 = true := by decide +kernel

/-- **By the theorem, for a call below a call**: at every place, first label, positive fuel and larger budget. -/
theorem nested (ι : Names) (k n extra : Nat) (v : Bool) : (twice 1).ways nest v =
    shares (((twice 1).flat nest).worldFrom ι k)
      (occurrences bit v (searchAt ((twice 1).read.runFrom nest ι k) (n + 1) (31 + extra)).answers) :=
  Body.count_read nest _ ι k n (Nat.le_trans (by decide +kernel) (Nat.le_add_right 31 extra)) v

theorem nested_rows : costs nest (twice 1) = ((31, 31), (7, 9)) ∧ counts nest (twice 1) true = (1, 0, 1) ∧
    counts nest (twice 1) false = (15, 16, 15) := by decide +kernel

/-- **From the program as it is**, by the theorem: split the open answers afterwards. -/
theorem split_after (n : Nat) (v : Bool) : (twice 0).ways unknown v = shares (((twice 0).flat unknown).world .top)
    (occurrences bit v ((searchAt ((twice 0).run unknown) (n + 1) 7).answers.flatMap halves)) :=
  Body.count_halves unknown _ n (by decide +kernel) v

/-! ## The names of step REP40 -/

/-- `unknown`, with a label. -/
def d : Src 0 := .bind (.free 0) (.var 0)
def bothC : Call 2 := .test (.var 1) (.var 0) (.lit false)
/-- `f <|> free`. The label 0 is also that of a draw in `d`. -/
def mixed : Call 0 := .or 0 (.call 5) (.free 1)

/-- **By the theorem**, for two calls at the places 0 and 1, and for a call at 5 below an own draw with the label 0. -/
theorem call_names (n : Nat) (v : Bool) :
    (Call.twice 0 1 bothC).ways d v = shares ((Call.twice 0 1 bothC).world d .root)
      (occurrences bit v (searchAt ((Call.twice 0 1 bothC).read.run d) (n + 1) 7).answers) ∧
    mixed.ways d v = shares (mixed.world d .root)
      (occurrences bit v (searchAt (mixed.read.run d) (n + 1) 7).answers) :=
  ⟨Call.count_read (by decide) n (by decide +kernel) v, Call.count_read (by decide) n (by decide +kernel) v⟩

/-- For `v`: the ways of the source, and the shares with the demand in the world `W`. -/
def named (p : Call 0) (W : World) (v : Bool) : Nat × Nat :=
  (p.ways d v, shares W (occurrences bit v (searchAt (p.read.run d) 1 (p.nodes d)).answers))

/-- **The names made at run time and the names given out in one pass differ, and so do their worlds.** Each run has the right
count in its own world. In the other world the answer seems to leave its draw open, and one way counts as two. -/
theorem wrong_world : (Call.call 5 : Call 0).world d .root = [(.prog [0, 5], 2)] ∧
    ((.call 0 : Body 1 0).flat unknown).world .top = [(.prog [0], 2)] ∧
    named (.call 5) [(.prog [0, 5], 2)] true = (1, 1) ∧ named (.call 5) [(.prog [0], 2)] true = (1, 2) := by decide +kernel

/-- **One place for two calls**: the labels aren't fresh. The second call is the first one again, and no world repairs it: `true`
has 1 way of 4, and the search says 1 of the 2 ways of one draw. -/
theorem one_place : ¬ Call.Fresh d (Call.twice 3 3 bothC) ∧ (Call.twice 3 3 bothC).ways d true = 1 ∧
    (Call.twice 3 3 bothC).ways d false = 3 ∧ named (Call.twice 3 3 bothC) [(.prog [0, 3], 2)] true = (1, 1) ∧
    named (Call.twice 3 3 bothC) [(.prog [0, 3], 2)] false = (3, 1) := by decide +kernel

/-! ## Broken uses -/

/-- **No fuel.** The demand itself needs a unit. The budget isn't exceeded and nothing is counted. -/
theorem no_fuel : (searchAt ((.call 0 : Body 1 0).read.run unknown) 0 3).flags.budgetCut = false ∧
    (searchAt ((.call 0 : Body 1 0).read.run unknown) 0 3).flags.narrowingCut = true ∧
    (searchAt ((.call 0 : Body 1 0).read.run unknown) 0 3).answers.length = 0 := by decide +kernel

/-- **A budget that was only observed**: 3 nodes finish `twice` and cut it after the change, which needs 5. -/
theorem observed : cut unknown (twice 0) 3 = false ∧ cut unknown (twice 0).read 3 = true ∧
    cut unknown (twice 0).read 5 = false := by decide +kernel

/-- `unknown` with the demand inside the definition. -/
def readInside : Defs 1 := .snoc .nil (Body.read (.bind .free (.var 0)))

/-- **The demand belongs around the program, not into its definitions**: a caller can still return a bit of its own. Once around
the program is enough for all definitions. -/
theorem misplaced : (.call 0 : Body 1 0).settled readInside = true ∧ (dead 0).settled readInside = false ∧
    counts readInside (dead 0) true = (2, 0, 2) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP31.Src.inner_lift' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Src.inner_lift
/-- info: 'Cleap.REP56.Body.enough_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.enough_read
/-- info: 'Cleap.REP56.Body.count_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.count_read
/-- info: 'Cleap.REP56.Body.count_halves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.count_halves
/-- info: 'Cleap.REP56.Body.opens_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Body.opens_nodes
/-- info: 'Cleap.REP40.Call.enough_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Call.enough_read
/-- info: 'Cleap.REP40.Call.count_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Call.count_read

end Cleap.Tests.REP64Calls
