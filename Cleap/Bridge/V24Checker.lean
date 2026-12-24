import Cleap.Bridge.V27Runs
import Cleap.Bridge.V27Write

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
the evaluator of `Cleap.Bridge.V27Runs` does. The lemma is part of the class's `says`, so a class without one can't be written. And
it comes with the writer of its arm (step V27.3), which production applies to the term handed over.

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
  /-- The proposition that `stated` states of a unit, with the class's lemma. -/
  says : V27Runs.Says
  /-- Why a unit isn't of the class's form; `none` when it is. -/
  misfit? : V24Decide.Subject → MetaM (Option String)
  /-- **Trusted.** What must be proved of a unit of the class, as a `PairGen.G3Stated`. -/
  stated : V24Decide.Subject → TermElabM Expr
  /-- **Trusted.** The arm of a unit for a term and a table. -/
  write : V24Decide.Subject → (term table : Expr) → MetaM Expr

/-- `List.filter`'s class: a recursion on a list with a predicate, decided by the term made from its source. -/
def filterClass : UnitClass where
  name := "a recursion on a list with a predicate"
  says := V27Runs.oblSays
  misfit? := V24Decide.misfit?
  stated u := do
    let (f, statement) ← V24Decide.reading u
    V24Decide.stated f statement
  write := V27Write.write

/-- The supported classes. -/
def classes : List UnitClass := [filterClass]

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
  dispatch classes u (·.stated u)

/-- **The arm of a level for a term and a table.** Trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Written] def written : TermElab := fun stx _ => do
  let term ← instantiateMVars (← elabTerm stx[2] none)
  let table ← instantiateMVars (← elabTerm stx[3] none)
  let u ← subjectOf stx[1].getId
  dispatch classes u (·.write u term table)

/-- The theorem that is to prove it. Not trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Evidence] def evidence : TermElab := fun stx _ =>
  return mkConst ((← unitOf stx[1].getId) ++ `occObl)

end Cleap.Bridge.V24Checker
