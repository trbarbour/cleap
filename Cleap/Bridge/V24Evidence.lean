import Cleap.Meta.PairTarget

/-!
# Cleap.Bridge.V24Evidence: generated data and evidence, for every command of refusal G3 (step V24.3)

doc/TASK-V24.md S6. What the commands of steps V20 to V23 share: closed terms, generated definitions of
data, and the test of a theorem as evidence. No command, and no program of a test.
-/

namespace Cleap.Bridge.V24Evidence

open Lean Meta Elab Term

/-- Elaborates a closed term against a type, failing on any error. -/
def elabClosed (stx : TSyntax `term) (ty : Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry <| Term.elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasSyntheticSorry then throwError "not fully elaborated"
  return e

/-- A value as a closed term of type `ty`, through its `Repr` (which prints full constructor names):
parsed and elaborated. Nothing rests on the round trip: H3 is stated about the reflected data, and
the kernel decides the validator's acceptance and the shape on it. No `ToExpr` instance is declared,
since one would change how every importing module's `#eval` prints these types. -/
def reflectRepr {α : Type} [Repr α] (x : α) (ty : Expr) : TermElabM Expr := do
  let txt := toString (repr x)
  let stx ← match Parser.runParserCategory (← getEnv) `term txt with
    | .ok stx => pure stx
    | .error e => throwError "internal: the record's text does not parse: {e}"
  elabClosed ⟨stx⟩ ty

/-- Adds a generated definition of data and records it for the audit. -/
def addGenData (n : Name) (ty val : Expr) : MetaM Unit := do
  addDecl (.defnDecl (mkDefinitionValEx n [] ty val .abbrev .safe []))
  if ← Cleap.Meta.Atomic.recordable n then Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.Atomic.checkpoint "decl"

/-- **Whether theorem `thm` is evidence of type `ty`** (W2): it is a registered generated proof,
and its type is `ty`, not merely its name the expected one. The reason when it is not. -/
def notEvidence? (thm : Name) (ty : Expr) : MetaM (Option String) := do
  let some ci := (← getEnv).find? thm | return some s!"there is no `{thm}`"
  unless ci matches .thmInfo _ do return some s!"`{thm}` is not a theorem"
  unless (Cleap.Meta.generatedProofExt.getState (← getEnv)).contains thm do
    return some s!"`{thm}` is not a registered generated proof"
  unless ci.type == ty do return some s!"`{thm}` has another type than this unit's"
  return none

end Cleap.Bridge.V24Evidence
