import Cleap.Meta.Alts
library_module generator

/-!
# Cleap.Meta.ParamEvidence: typing and the bound for definitions with parameters (step S5)

Metaprogram module. doc/TASK-S5.md, Fable's ruling A11 (REPORT-S5). The typing and bound
generators (`emitTyping`, `emitAlts`) serve queries (fuel and supply only), and match sites
(`emitTypedGroup`, `emitAltsGroup`). A plain definition with parameters, such as
`dbl a = add a a`, got neither, so a query calling it got neither either. This module proves,
for a plain lift `f.L` (no match of its own),

* `f.L.typed : ∀ args Γ, (typing of the lifted arguments) → TermTyping.Typed Γ (f.L args)`
  (statement `typedStmt`, as `u.L.typed` for a match unit);
* `f.L.aw : ∀ args, (bounds of the lifted arguments) → AltShape.AW 2 (f.L args)`
  (statement `awStmt`, as `u.L.aw`),

by unfolding `f.L` and the walks `cleap_typed` and `cleap_alts` with the callees' lemmas, and
registers them so that callers find them. A failure is recorded with its reason and leaves
everything else in place (K11).
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- Whether `lift` is a query (fuel and supply only, or fuel only). -/
def isQueryLift (lift : Name) : CommandElabM Bool := do
  let ty ← liftTermElabM do inferType (← mkConstWithLevelParams lift)
  liftTermElabM <| forallTelescopeReducing ty fun xs _ => do
    let tys : Array Expr ← xs.mapM fun x => inferType x
    return tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply ||
      tys.size == 1 && tys[0]!.isConstOf ``Nat

/-- Runs one proof attempt; on failure, the environment and messages are restored and the
reason returned (as `attempt`, for a `TermElabM` proof). -/
def attemptTerm (x : TermElabM Unit) : CommandElabM (Option String) :=
  attempt (liftTermElabM x)

/-- `f.L.typed` for a plain lift with parameters. -/
def emitTypingParam (lift : Name) : CommandElabM Unit := do
  let record (why : String) : CommandElabM Unit :=
    modifyEnv fun env => noTypedExt.addEntry env (lift, why)
  unless cleap.typing.get (← getOptions) do
    record typingOffReason; return
  let env ← getEnv
  let base := lift.getPrefix
  if let some v := env.find? lift |>.bind (·.value?) then
    for c in v.getUsedConstants do
      if (typedExt.getState env).contains c then continue
      if let some why := (noTypedExt.getState env).find? c then
        record s!"it calls `{c.replacePrefix base .anonymous}`, which is not typed: {why}"; return
  let lemmas := typedLemmaIdents env ++ typedCallees env lift
  let name := lift ++ `typed
  let why? ← attemptTerm do
    let fc ← mkConstWithLevelParams lift
    let stmt ← typedStmt env fc (← inferType fc)
    let ns := freshIdents stmt
    let unf ← liftUnfold env lift
    addTheorem name stmt (← `(Parser.Tactic.tacticSeq|
      intro $ns*; simp only [$unf,*]; cleap_typed [$lemmas,*]))
  if let some why := why? then record why; return
  recordGeneratedProofs #[name]
  modifyEnv fun env => typedExt.addEntry env (lift, name)

/-- `f.L.aw` for a plain lift with parameters. -/
def emitAltsParam (lift : Name) : CommandElabM Unit := do
  let record (why : String) : CommandElabM Unit :=
    modifyEnv fun env => noAltsExt.addEntry env (lift, why)
  let env ← getEnv
  let base := lift.getPrefix
  if let some v := env.find? lift |>.bind (·.value?) then
    for c in v.getUsedConstants do
      if (altsExt.getState env).contains c then continue
      if let some why := (noAltsExt.getState env).find? c then
        record s!"it calls `{c.replacePrefix base .anonymous}`, which has no bound: {why}"; return
  let lemmas := altsLemmaIdents env ++ altsCallees env lift
  let name := lift ++ `aw
  let why? ← attemptTerm do
    let fc ← mkConstWithLevelParams lift
    let stmt ← awStmt env fc (← inferType fc)
    let ns := freshIdents stmt
    let unf ← liftUnfold env lift
    addTheorem name stmt (← `(Parser.Tactic.tacticSeq|
      intro $ns*; simp only [$unf,*]; cleap_alts [$lemmas,*]))
  if let some why := why? then record why; return
  recordGeneratedProofs #[name]
  modifyEnv fun env => altsExt.addEntry env (lift, name)

end Cleap.Meta
