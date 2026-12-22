import Cleap.Bridge.V21Exact
import Cleap.Bridge.V21ListCase
import Cleap.Meta.PairTarget

/-!
# Cleap.Bridge.V21Matcher: `#logic_matcher_class`, a list matcher's evidence generated (step V21.4)

doc/TASK-V21.md W8, H4. `#logic_matcher_class M` proves, for the lifted one-level matcher with
levels `M.L` and `M.G`, that it is a matcher on a list (`IsCaseListL`, `IsCaseListG`, each equation
by `rfl`, and as written: `V21Exact.exactly`, so that it runs a continuation once), and emits `M.listCase : ∀ …, ListCase M.L`: the continuation it runs on a path is the one
the scrutinee selects there, on the selected head and tail, at most one per path, and its result
depends on the continuations nowhere else. The binders are the matcher's own. A matcher on another
type, or with another continuation, is refused, and nothing is emitted: the command runs under
`Cleap.Meta.Atomic.atomically`.
-/

namespace Cleap.Bridge.V21Matcher

open Lean Meta Elab Command Term

/-- Elaborates a term of type `ty`, failing on any error or anything left open. -/
def elabAt (stx : TSyntax `term) (ty : Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry <| elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar || e.hasSyntheticSorry then throwError "not fully elaborated"
  return e

/-- **`#logic_matcher_class u`**: see the module's documentation. -/
def matcherClass (u : Name) : TermElabM Unit := do
  let refuse {γ : Type} (msg : MessageData) : TermElabM γ :=
    throwError m!"#logic_matcher_class: `{u}` is not a matcher on a list: {msg}"
  let L := u ++ `L
  let G := u ++ `G
  for n in [L, G] do
    unless (← getEnv).contains n do refuse m!"there is no `{n}`"
  let (ty, val) ← forallTelescope (← inferType (mkConst L)) fun xs _ => do
    let lead ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    let Lx := mkAppN (mkConst L) lead
    let Gx := mkAppN (mkConst G) lead
    let stmt ← try mkAppM ``V21ListCase.ListCase #[Lx]
      catch _ => refuse m!"its levels are not a fuel, a continuation for `nil`, one for `cons` \
        that takes the head and the tail, and a list"
    for cls in [← mkAppM ``V21ListCase.IsCaseListL #[Lx, Gx], ← mkAppM ``V21ListCase.IsCaseListG #[Gx]] do
      if let some why ← V21Exact.exactly cls #[L, G] then refuse why
    let l ← exprToSyntax Lx
    let g ← exprToSyntax Gx
    let val ← try elabAt (← `(V21ListCase.listCase_of (M := $l) (G := $g)
        ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
        ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ => rfl⟩)) stmt
      catch e => refuse m!"an equation does not hold by `rfl`: {e.toMessageData}"
    return (← mkForallFVars lead stmt, ← mkLambdaFVars lead val)
  Cleap.Meta.PairGen.addGenTheorem (u ++ `listCase) ty val
  logInfo m!"#logic_matcher_class {u}: a matcher on a list; {u ++ `listCase} (H4 of step V21)"

/-- `#logic_matcher_class u` (step V21.4). -/
syntax (name := logicMatcherClass) "#logic_matcher_class " ident : command

/-- The entry point of `#logic_matcher_class`, under the shared rollback wrapper. -/
@[command_elab logicMatcherClass] def elabLogicMatcherClass : CommandElab := fun stx => do
  let u := stx[1].getId
  Cleap.Meta.Atomic.atomically <| liftTermElabM <| matcherClass u

end Cleap.Bridge.V21Matcher
