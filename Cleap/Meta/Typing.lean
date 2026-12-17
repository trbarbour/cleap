import Cleap.Meta.Goodness
import Cleap.PreludeTyping
import KicsLean.SortedAnswers

/-!
# Cleap.Meta.Typing: generated typing of queries (step N2d, stage 1)

Metaprogram module. doc/reports/REPORT-N2.md §8; Fable's plan; D39 (a query needs evidence
that its program uses the generated sort context). For a query `q` (fuel and supply only) with
a generated context `q.ctx`, the generator proves

* `q.typed : ∀ n, SortedTerm.Typed q.ctx (q.L n Supply.root)`, by `cleap_typed` over the
  per-construct typing lemmas (`KicsLean.SortedGeneric`, `Cleap.PreludeTyping`, each connected
  type's `T.L.*_typed`);
* `q.ctx_flat : FlatCtx q.ctx`, when every data root is a number or a Boolean;
* `q.sorted_iff_raw : ∀ v, answers q.ctx q.R.run v ↔ answersRaw q.R.run v`, from the two and
  the result type's `Conserves` instance (`KicsLean.answers_iff_raw`).

**Scope (stage 1).** A query whose body is a plain lift, of a result type with a `SortedTerm`
instance (not products). A failure is recorded (`noTypedExt`) and leaves everything else in
place (K11); `#logic_typing q` shows the evidence or the reason.
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- Typing proofs: `q.L ↦ q.typed`. -/
initialize typedExt : MapExt Name ← registerMapExt `Cleap.Meta.typedExt

/-- Why a query has no typing proof. -/
initialize noTypedExt : MapExt String ← registerMapExt `Cleap.Meta.noTypedExt

/-- The lemmas `cleap_typed` may use: the generic ones and every connected type's. -/
def typedLemmaIdents (env : Environment) : Array Ident := Id.run do
  let mut out : Array Ident := #[
    mkCIdent ``KicsLean.ensure.L_typed, mkCIdent ``Cleap.choice2_typed,
    mkCIdent ``KicsLean.choiceOK_branch, mkCIdent ``KicsLean.SortedTerm.hole_typed,
    mkCIdent ``KicsLean.TypedShape.fail_typed, mkCIdent ``KicsLean.TypedShape.cut_typed,
    mkCIdent ``KicsLean.TypedShape.choice_typed, mkCIdent ``KicsLean.TypedShape.guard_typed]
  for (_, c) in (connectionExt.getState env).toList do
    out := out ++ c.typedLemmas.map mkCIdent
  return out

/-- Runs `x` as one all-or-nothing attempt: on an exception or a new error, the environment and
messages are restored and the reason returned. -/
def attempt (x : CommandElabM Unit) : CommandElabM (Option String) := do
  let env0 ← getEnv
  let msgs0 := (← get).messages
  let errors0 := msgs0.toList.filter (·.severity == .error) |>.length
  let restore : CommandElabM Unit := do
    setEnv env0
    modify fun st => { st with messages := msgs0 }
  try
    x
    let new := (← get).messages.toList.drop msgs0.toList.length
    let errors := (← get).messages.toList.filter (·.severity == .error) |>.length
    if errors > errors0 then
      let why ← match new.find? (·.severity == .error) with
        | some m => m.data.toString
        | none => pure "did not elaborate"
      restore
      return some why
    return none
  catch e =>
    let why ← (← addMessageContext e.toMessageData).toString
    restore
    return some why

/-- Typing of the query lifted as `lift` (stage 1), with its flatness and conservation. -/
def emitTyping (lift : Name) : CommandElabM Unit := do
  let env ← getEnv
  let base := lift.getPrefix
  let ctx := base ++ `ctx
  let record (why : String) : CommandElabM Unit :=
    modifyEnv fun env => noTypedExt.addEntry env (lift, why)
  unless env.contains ctx do
    record "no generated sort context"; return
  let ty ← liftTermElabM do inferType (← mkConstWithLevelParams lift)
  let isQuery ← liftTermElabM <| forallTelescopeReducing ty fun xs _ => do
    let tys : Array Expr ← xs.mapM fun x => inferType x
    return tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply
  unless isQuery do
    record "typing is generated for queries (fuel and supply only)"; return
  let sorted ← liftTermElabM <| forallTelescopeReducing ty fun _ b => do
    let msgs0 ← Core.getMessageLog
    let ok ← try
        let _ ← Term.withoutErrToSorry <| Term.elabTermEnsuringType
          (← `(KicsLean.SortedTerm.srt $(← Term.exprToSyntax b))) (mkConst ``KicsLean.Srt)
        Term.synthesizeSyntheticMVarsNoPostponing
        let errs (l : MessageLog) := l.toList.filter (·.severity == .error) |>.length
        pure (errs (← Core.getMessageLog) == errs msgs0)
      catch _ => pure false
    Core.setMessageLog msgs0
    return ok
  unless sorted do
    record "the result type has no `SortedTerm` instance (typing of products is not generated)"
    return
  let lemmas := typedLemmaIdents env
  let typed := base ++ `typed
  if let some why ← attempt (atRoot <| withScope
      (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
      theorem $(mkIdent typed):ident : ∀ n,
          KicsLean.SortedTerm.Typed $(mkCIdent ctx) ($(mkCIdent lift) n KicsLean.Supply.root) := by
        intro n; simp only [$(mkCIdent lift):ident]; cleap_typed [$lemmas,*]))) then
    record why; return
  modifyEnv fun env => typedExt.addEntry env (lift, typed)
  let mut proofs := #[typed]
  let flat := base ++ `ctx_flat
  let ctxR := mkCIdent (base ++ `ctxR)
  let flatOk := (← attempt (atRoot <| withScope
      (fun sc => { sc with opts := Elab.async.set sc.opts false }) <| elabCommand (← `(command|
      theorem $(mkIdent flat):ident : KicsLean.FlatCtx $(mkCIdent ctx) := by
        intro p a b h
        simp only [$(mkCIdent ctx):ident, $ctxR:ident] at h
        repeat (first | (split at h) | cases h))))).isNone
  let iff := base ++ `sorted_iff_raw
  let recordIff (why : String) : CommandElabM Unit :=
    modifyEnv fun env => noTypedExt.addEntry env (iff, why)
  unless flatOk do
    recordIff "the sort context is not flat (a data root of product sort)"
  if flatOk then
    proofs := proofs.push flat
    let prog : Term ← if env.contains (base ++ `R) then `($(mkCIdent (base ++ `R)).run)
      else `($(mkCIdent lift))
    let v := mkIdent `v
    match ← attempt (atRoot <| elabCommand (← `(command|
        theorem $(mkIdent iff):ident : ∀ $v:ident,
            KicsLean.answers $(mkCIdent ctx) $prog $v ↔ KicsLean.answersRaw $prog $v :=
          fun $v => KicsLean.answers_iff_raw $(mkCIdent flat) $(mkCIdent typed) $v))) with
    | none => proofs := proofs.push iff
    | some _ => recordIff "the result type has no `Conserves` instance"
  recordGeneratedProofs proofs

/-- `#logic_typing q`: the typing evidence generated for the query `q` (step N2d), or why
there is none: `q.typed`, and `q.sorted_iff_raw` (conservation). -/
syntax (name := logicTyping) "#logic_typing " ident : command

@[command_elab logicTyping] def elabLogicTyping : CommandElab := fun stx => do
  let lift ← liftCoreM <| realizeGlobalConstNoOverload (mkIdentFrom stx[1] (stx[1].getId ++ `L))
  let q := lift.getPrefix
  let shown := stx[1].getId
  let rel (t : Name) : Name := t.replacePrefix q shown
  let env ← getEnv
  let typed := match typedExt.getState env |>.find? lift with
    | some t => s!"typed: {rel t}"
    | none => s!"not typed: {(noTypedExt.getState env).find? lift |>.getD "not a lifted query"}"
  let iff := q ++ `sorted_iff_raw
  let cons := if env.contains iff then s!"conserving: {rel iff}"
    else match (noTypedExt.getState env).find? iff with
      | some why => s!"not conserving: {why}"
      | none => "not conserving: not typed"
  logInfo m!"{shown}: {typed}; {cons}"

end Cleap.Meta
