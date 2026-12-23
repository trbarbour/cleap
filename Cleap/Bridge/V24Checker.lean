import Cleap.Bridge.V24Decide

/-!
# Cleap.Bridge.V24Checker: the exception to refusal G3 for `List.filter`'s class, where this is imported (steps V24.4, V25)

doc/TASK-V24.md S7, doc/TASK-V25.md H2 and H4. Production looks the two elaborators up by their names and
this module's (`PairGen.G3Policy.checker`), in the environment that it checks. Importing the module is all that
is needed.

**One dispatcher, and one entry for each supported class** (step V26.1, doc/TASK-V26.md K4). `classes` is the
list. A class says whether a unit fits it, by what the unit is, and what must be proved of a unit that does. A
unit that fits none is refused. One that fits two is an error: the classes would have to agree on what protects
it, and nothing here checks that.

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
  /-- Why a unit isn't of the class's form; `none` when it is. -/
  misfit? : V24Decide.Subject → MetaM (Option String)
  /-- **Trusted.** What must be proved of a unit of the class, as a `PairGen.G3Stated`. -/
  stated : V24Decide.Subject → TermElabM Expr

/-- `List.filter`'s class: a recursion on a list with a predicate, decided by the term made from its source. -/
def filterClass : UnitClass where
  name := "a recursion on a list with a predicate"
  misfit? := V24Decide.misfit?
  stated u := do
    let (f, statement) ← V24Decide.reading u
    V24Decide.stated f statement

/-- The supported classes. -/
def classes : List UnitClass := [filterClass]

/-- **The one dispatcher** (K4): the obligation of the one class that a unit fits. -/
def dispatch (cs : List UnitClass) (u : V24Decide.Subject) : TermElabM Expr := do
  let tried ← cs.mapM fun c => return (c, ← c.misfit? u)
  match tried.filter (·.2.isNone) with
  | [(c, _)] => c.stated u
  | [] => throwError "`{u.unit}` is in no supported class:{String.join
      (tried.map fun (c, why) => s!"\n{c.name}: {why.getD ""}")}"
  | cs => throwError "internal: `{u.unit}` is in {cs.length} classes ({"; ".intercalate (cs.map (·.1.name))}), \
      and one has to answer for it"

/-- **What must be proved of a level.** Trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Obligation] def obligation : TermElab := fun stx _ => do
  let u ← unitOf stx[1].getId
  let some s ← V24Decide.subject? u | throwError "`{u}` is not a lifted unit"
  dispatch classes s

/-- The theorem that is to prove it. Not trusted. -/
@[term_elab Cleap.Meta.PairGen.g3Evidence] def evidence : TermElab := fun stx _ =>
  return mkConst ((← unitOf stx[1].getId) ++ `occObl)

end Cleap.Bridge.V24Checker
