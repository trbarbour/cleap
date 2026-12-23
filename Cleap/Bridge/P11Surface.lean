import Cleap.Bridge.P11Alias
import Cleap.Meta.PairEnvEmit

/-!
# Step P11.0, G1: what the surface, the reader and the lift accept (doc/TASK-P11.md)

The pinned list of P11.0, after the step's changes (Fable's rulings 1, 2 and 2b,
/mnt/project-files/p11/). The history (what refused before the step) is in
doc/reports/REPORT-P11.md F1.

* **Form A**, the query (`Cleap.Bridge.P11Query.qa`): lifts, reads (`qa_reads`), and its
  context, typing, goodness, bound, order, key consistency and legality are generated.
* **The projection is an atom operand only**: outside an `atom!` operand, as a `=:=` operand, and
  of a term that is not a variable, `Prod.fst` and `Prod.snd` are refused by the lifter.
* **A projection of a pair that is a choice at run time** lifts, but its goodness is not generated:
  `OpsGoodS` has a case for the projection of a hole only.
* **Forms B, C and D are different programs**: B and C open the pair with `match`, which narrows it
  (a choice at the pair's root); D builds the pair from two number unknowns.
* **The reader** refuses a pair `match` whose body does not first inspect a field.
* **`#logic_pair_source`** (step V9's emitter) refused the query until step V11: its result is the
  pair variable, not a pair built from fields. Since step V11.4 its joint route emits `qa.sourceA`
  (pinned in `Cleap.Bridge.B8Client`, the query's fresh client; P11.6 closed).
* **The control** (atom equality instead of the alias): lifts with generated evidence; the store
  has two columns and an equation, no alias decision; with `p.1 ≤ 0` added, the default schedule
  leaves the leaf undecided at every round it runs, and proves no absence.
-/

namespace Cleap.Bridge.P11Surface

open KicsLean Cleap.Bridge
open Cleap.Std (N)
open Cleap.Std.N

/-! ## The projection outside an atom operand -/

/--
error: logic: `Prod.fst` is lifted only as an `atom!` operand applied to a variable: projection is an atom operand only (step P11); open the pair with `match` to use its fields elsewhere
-/
#guard_msgs in
@[logic] def gOut : N := let p : N × N := free; p.1

/--
error: logic: `Prod.fst` is lifted only as an `atom!` operand applied to a variable: projection is an atom operand only (step P11); open the pair with `match` to use its fields elsewhere
-/
#guard_msgs in
@[logic] def gUnify : N × N := let p : N × N := free; (p.1 =:= p.2) &> p

/--
error: logic: `Prod.fst` is lifted only as an `atom!` operand applied to a variable: projection is an atom operand only (step P11); open the pair with `match` to use its fields elsewhere
-/
#guard_msgs in
@[logic] def gNonVar : N × N := atom!(1 ≤ (free : N × N).1) &> (free : N × N)

/-! ## The projection of a pair that is a choice at run time -/

@[logic] def gChoice : N × N := let p : N × N := (free <|> free); atom!(1 ≤ p.1) &> p

/-- The program is lifted (`gChoice.L`), but no goodness is generated (`gChoice.good`). -/
def gChoiceGenerated : Lean.Elab.Command.CommandElabM (Bool × Bool) := do
  let env ← Lean.getEnv
  return (env.contains `Cleap.Bridge.P11Surface.gChoice.L,
    env.contains `Cleap.Bridge.P11Surface.gChoice.good)

/-- info: (true, false) -/
#guard_msgs in #eval gChoiceGenerated

/-! ## Forms B, C, D: different programs -/

/-- B: open the pair, constrain the first field, return the pair. -/
@[logic] def gB : N × N := let p : N × N := free; match p with | (a, _) => atom!(1 ≤ a) &> p

/-- C: open the pair, constrain the first field, return the rebuilt pair. -/
@[logic] def gC : N × N :=
  let p : N × N := free
  match p with
  | (a, b) => atom!(1 ≤ a) &> (a, b)

/-- D: the pair built from two number unknowns. -/
@[logic] def gD : N × N := let a : N := free; let b : N := free; atom!(1 ≤ a) &> (a, b)

/-- Whether a pair program begins by narrowing the pair at root `[0]`. -/
def narrowsRoot : Prod.L Cleap.Std.N.L Cleap.Std.N.L → Bool
  | .choice i _ _ => i == .prog [0]
  | _ => false

/-- Whether a pair program is a guard above a pair built from two fields. -/
def guardsBuilt : Prod.L Cleap.Std.N.L Cleap.Std.N.L → Bool
  | .guard _ _ (.mk _ _) => true
  | _ => false

/-- The query does not narrow; B and C narrow the pair; D is a guard above a built pair. -/
theorem forms_differ :
    narrowsRoot (Cleap.Bridge.P11Query.qa.L 1 Supply.root) = false ∧
      narrowsRoot (gB.L 1 Supply.root) = true ∧ narrowsRoot (gC.L 1 Supply.root) = true ∧
      guardsBuilt (gD.L 1 Supply.root) = true := by
  decide +kernel

/-! ## A `match` on an unknown pair whose body inspects no field first: refused by the reader until step G15.1,
which reads it (an unknown pair always has its constructor) -/

@[logic] def gSwap : N × N := let p : N × N := free; match p with | (a, b) => (b, a)

/--
info: Source.Tm.free.let_
  ((Source.Tm.var Source.Var.here).let_
    ((Source.Tm.var Source.Var.here).snd.pair
      (Source.Tm.var Source.Var.here).fst)) : Source.Tm [] (Source.Ty.nat.pair Source.Ty.nat)
-/
#guard_msgs in #check source% gSwap

/-! ## Step V9's emitter and the query (V11.0)

Until step V11 the pin here was `#logic_pair_source Cleap.Bridge.P11Query.qa` refused with
"a guard whose body `var` is not a pair" (V9's rule read a result built with `.mk` and a binding
guard). Since step V11.4 the emitter's joint route accepts the query; the command is run once, in
`Cleap.Bridge.B8Client`, so that its declarations are emitted in one module. -/

/-! ## The control: atom equality instead of the alias -/

/-- The fields equated by an atom, then `p.0 ≥ 1`. -/
@[logic] def gEq : N × N :=
  let p : N × N := free
  atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> p

/-- The control with `p.1 ≤ 0`. -/
@[logic] def gEq8 : N × N :=
  let p : N × N := free
  atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> atom!(p.2 ≤ 0) &> p

/-- The control's evidence is generated. -/
example : (∀ n, LegalS gEq.ctx [] (gEq.L n Supply.root)) ∧
    (∀ n σ, KeyCons (β := N × N) σ (gEq.L n Supply.root)) :=
  ⟨gEq.legal, gEq.keyCons⟩

/-- The control at the default schedule: round 3 witnesses `[1, 1]` on **two** columns, the two
fields, with no alias decision (the pair opened at the post only). -/
theorem gEq_round3 : (roundI gEq.ctx 0 defaultSchedule gEq.L 3).candidates.map
    (fun c => (c.answer.branch.map, c.answer.branch.clog.cols,
      match c.label with | .witnessed m => some m | .unresolved => none)) =
    [([(.prog [0], .ctor 0 2)], [.arg 0 (.prog [0]), .arg 1 (.prog [0])], some [1, 1])] := by
  decide +kernel

/-- The control with `p.1 ≤ 0` at the default schedule: rounds 0 and 1 are cut by the node budget;
rounds 2 to 4 have one candidate, unresolved, and are not exhaustive (`undecided`): no absence is
claimed. Compare M8 (`Cleap.Bridge.P11Alias.m8_rounds`), whose alias closes the leaf. -/
theorem gEq8_rounds : (List.range 5).map (fun j =>
    let r := roundI gEq8.ctx 0 defaultSchedule gEq8.L j
    (r.candidates.map (fun c => match c.label with | .witnessed _ => true | .unresolved => false),
      r.flags.budgetCut, r.flags.undecided, r.exhaustive)) =
    [([], true, false, false), ([], true, false, false), ([false], false, true, false),
      ([false], false, true, false), ([false], false, true, false)] := by
  decide +kernel

end Cleap.Bridge.P11Surface
