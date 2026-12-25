import Cleap.Bridge.V27Runs
import Cleap.Bridge.V31Write

/-!
# Cleap.Bridge.V24Checker: the exception to refusal G3 for `List.filter`'s class, where this is imported (steps V24.4, V25)

doc/TASK-V24.md S7, doc/TASK-V25.md H2 and H4. Production looks the three elaborators up by their names and
this module's (`PairGen.G3Policy.checker`), in the environment that it checks. Importing the module is all that
is needed.

**One dispatcher, and one entry for each supported class** (step V26.1, doc/TASK-V26.md K4). `classes` is the
list. A class says whether a unit fits it, by what the unit is, and what must be proved of a unit that does. A
unit that fits none is refused. One that fits two is an error: the classes would have to agree on what protects
it, and nothing here checks that.

**A class comes with its lemma** (step V27.2, doc/TASK-V27.md H3, H7): what its obligation says of runs is what
the evaluator of `Cleap.Bridge.V27Runs` does. The lemma is part of the class's `says`, and a class whose
statement isn't an instance of that obligation is refused. And
it comes with the writer of its arm (step V27.3), which production applies to the term handed over, and of the rest
of the unit: its matcher (step V28), its level's other arms and its fuel function (step V29).

**Neither text is elaborated in the asking module's scope** (step V33). The statement and the writer's arms are
templates that Lean elaborated in `Cleap.Bridge.V31Templates`, and names are put in. The class's own checks of the
unit are all kept beside them.

`List.filter`'s class is the only one. Its obligation is `V24Decide.reading`: it decides on the unit again each
time, and states the obligation on the unit's own term and table. `evidence` is the theorem that
`#logic_occurrences` proves for the unit, and production checks it. A unit outside the class, a limit of the
analysis, or evidence that isn't this unit's leaves the refusal as it is.
-/

namespace Cleap.Bridge.V24Checker

open Lean Meta Elab Term

/-- The unit whose level is `G`. -/
def unitOf (G : Name) : TermElabM Name := do
  let .str u "G" := G | throwError "`{G}` is not a unit's level"
  return u

-- no automatic lemmas: over fields in `MetaM` they need `Classical.choice` (audit rule R9)
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- **A class of units with an obligation of its own.** -/
structure UnitClass where
  name : String
  /-- The class's obligation with its lemma: a constant of type `V27Runs.Says`. What `stated` gives has to be an
  instance of this obligation (`UnitClass.obligation`). It is a name, since the two are compared as expressions. -/
  says : Name
  /-- Why a unit isn't of the class's form; `none` when it is. -/
  misfit? : V24Decide.Subject → MetaM (Option String)
  /-- **Trusted.** What must be proved of a unit of the class, as a `PairGen.G3Stated`. -/
  stated : V24Decide.Subject → TermElabM Expr
  /-- **Trusted.** The constants that the statement has to be about, directly (step V33). -/
  target : V24Decide.Subject → V33Statement.Target
  /-- **Trusted.** The arm of a unit for a term and a table, and the rest of the unit. -/
  write : V24Decide.Subject → (term table : Expr) → MetaM Cleap.Meta.PairGen.G3Written

/-- `List.filter`'s class: a recursion on a list with a predicate, decided by the term made from its source. -/
def filterClass : UnitClass where
  name := "a recursion on a list with a predicate"
  says := ``V27Runs.oblSays
  misfit? := V24Decide.misfit?
  stated u := do
    let (f, statement) ← V24Decide.reading u
    V24Decide.stated f statement
  target := V24Decide.Subject.target
  write := V31Write.write

/-- The supported classes. -/
def classes : List UnitClass := [filterClass]

/-- **What must be proved of a unit of the class**, once it is known to be what the class's lemma is about (step
V27.2, H7): for every element type, the obligation of `says` on five arguments. -/
def UnitClass.obligation (c : UnitClass) (u : V24Decide.Subject) : TermElabM Expr := do
  let some ci := (← getEnv).find? c.says | throwError "{c.name}: there is no `{c.says}`"
  unless ci.levelParams.isEmpty && ci.type.isConstOf ``V27Runs.Says do
    throwError "{c.name}: `{c.says}` is not an obligation with its lemma"
  let e ← c.stated u
  let_expr Cleap.Meta.PairGen.G3Stated _ _ _ _ _ statement := e |
    throwError "{c.name}: its obligation isn't given with its data"
  forallTelescope statement fun xs p => do
    let args := p.getAppArgs
    let same ← if xs.size == 2 && args.size ≥ 5 then
        let said := mkAppN (Lean.mkConst ``V27Runs.Says.obl) (#[Lean.mkConst c.says] ++ xs ++ args.extract (args.size - 5))
        try check said; isDefEq said p catch _ => pure false
      else pure false
    unless same do throwError "{c.name}: what it states is not the obligation of `{c.says}`, so no lemma says what \
      it means for the runs"
  -- whatever `stated` did, what it gives is the statement about this unit, and about the data beside it
  if let some why ← V33Statement.directFault? (c.target u) (← Cleap.Meta.PairGen.G3Reading.ofStated e) then
    throwError "{c.name}: its obligation is not directly about `{u.unit}`: {why}"
  return e

/-- **The one dispatcher** (K4): the one class that a unit fits. -/
def dispatch {β : Type} (cs : List UnitClass) (u : V24Decide.Subject) (k : UnitClass → TermElabM β) :
    TermElabM β := do
  let whys ← cs.mapM fun c => (c.misfit? u : TermElabM _)
  match (cs.zip whys).filter (·.2.isNone) with
  | [(c, _)] => k c
  | [] => throwError "`{u.unit}` is in no supported class:{String.join
      ((cs.zip whys).map fun (c, why) => s!"\n{c.name}: {why.getD ""}")}"
  | cs => throwError "internal: `{u.unit}` is in {cs.length} classes ({"; ".intercalate (cs.map (·.1.name))}), \
      and one has to answer for it"

/-- The lifted unit whose level is `G`. -/
def subjectOf (G : Name) : TermElabM V24Decide.Subject := do
  let u ← unitOf G
  let some s ← V24Decide.subject? u | throwError "`{u}` is not a lifted unit"
  return s

/-- **What must be proved of a level.** Trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Obligation] def obligation : TermElab := fun stx _ => do
  let u ← subjectOf stx[1].getId
  dispatch classes u (·.obligation u)

/-- **The arm of a level for a term and a table, and the rest of its unit.** Trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Written] def written : TermElab := fun stx _ => do
  let term ← instantiateMVars (← elabTerm stx[2] none)
  let table ← instantiateMVars (← elabTerm stx[3] none)
  let u ← subjectOf stx[1].getId
  dispatch classes u fun c => do (← c.write u term table).toText

/-- The theorem that is to prove it. Not trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Evidence] def evidence : TermElab := fun stx _ =>
  return mkConst ((← unitOf stx[1].getId) ++ `occObl)

end Cleap.Bridge.V24Checker
