import Cleap.Bridge.REP124Auto

/-!
# Cleap.Bridge.REP134Read: late agreement for a match on an expression with a match in it (step REP134, an experiment)

doc/TASK-LEAN-AFTER-1201.md, "REP134"; doc/reports/REPORT-REP134.md. `source%` refused a match on `let y := free; match y …`
until step REP145's change was adopted. The refusal wasn't about the scopes: Lean puts an annotation (`mdata`, for the editor)
around a match on an expression, and the reader had no case for an annotation. It reads these queries itself now. **`nested% q`** is the reader of `source%`, on the same term
without its annotations.

* `bare` takes the annotations off. An annotation binds nothing, so every index keeps its meaning. The kernel compares the result
  with the original.
* `readBare` gives that term to the reader of `source%`, by a definition that is dropped again. No rule of the reader is copied,
  and what it refuses for another reason stays refused.
* **`nested_agreement% q`** proves `LateFollows q.L (textOf (nested% q))` with `proveFollows` of step REP124, or for each value
  of a bit from outside. So the text is checked against the generated program, labels included. The reader is not trusted.

This step changed none of `source%`, `agreement%` and `late_agreement%`. **No command, rule or table reads this module.**
-/

namespace Cleap.REP134

open Lean Meta Elab Term
open Cleap.REP76 («public» at1)
open Cleap.REP101 (textOf)
open Cleap.REP124 (proveFollows)

/-- Why there is no text or no proof. -/
def refuse {α : Type} (what : MessageData) : MetaM α := throwError "nested%: {what}"

/-- **The term without its annotations.** Nothing else changes. -/
def bare (e : Expr) : CoreM Expr := Core.transform e (pre := fun
  | .mdata _ e => return .visit e
  | _ => return .continue)

/-- **The reader of `source%` on the bare term** of the query `q`. The environment is as before afterwards. -/
def readBare (q : Name) : MetaM Expr := withoutModifyingEnv do
  let skeleton := Cleap.Meta.skelRoot ++ q
  let some (.defnInfo info) := (← getEnv).find? skeleton | refuse m!"`{q}` has no skeleton"
  -- The reader looks a recursion up by its name, so it gets the original.
  if (Structural.eqnInfoExt.find? (← getEnv) skeleton).isSome || (WF.eqnInfoExt.find? (← getEnv) skeleton).isSome then
    return (← Bridge.Extract.ofDeclOpenWith q).1
  let value ← bare info.value
  match Kernel.isDefEq (← getEnv) {} info.value value with
  | .ok true => pure ()
  | _ => refuse m!"internal error, the bare term differs"
  let copy := q ++ `bare
  addDecl (.defnDecl { info with name := Cleap.Meta.skelRoot ++ copy, value, all := [Cleap.Meta.skelRoot ++ copy] })
  return (← Bridge.Extract.ofDeclOpenWith copy).1

/-- The query that `id` names, by its generated program. -/
def queryOf (id : Ident) : TermElabM Name := do
  try return (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))).getPrefix
  catch _ => refuse m!"`{id.getId}` is not a `@[logic]` definition"

/-- **`nested% q`**: the source term of `q`, also if a match is on an expression with a match in it. -/
elab (name := nestedStx) "nested% " id:ident : term => do readBare (← queryOf id)

/-- **`nested_agreement% q`**: the generated program of `q` follows the text of `nested% q`, with the generator's labels. -/
elab (name := agreeStx) "nested_agreement% " id:ident : term => do
  let n ← queryOf id
  let q := Lean.mkConst (n ++ `L)
  let arity ← forallTelescope (← whnf (← inferType q)) fun xs ty => do
    unless ← isDefEq ty (Lean.mkConst ``_root_.Bool.L) do refuse m!"the result isn't a bit:{indentExpr ty}"
    let some s := xs[1]? | refuse m!"`{n}` draws nothing"
    unless ← isDefEq (← inferType s) (Lean.mkConst ``KicsLean.Supply) do refuse m!"`{n}` draws nothing"
    return xs.size
  let text ← mkAppM ``textOf #[← readBare n]
  match arity with
  | 2 => proveFollows q text
  | 3 => withLocalDeclD `b (Lean.mkConst ``Bool) fun b => do
    mkLambdaFVars #[b] (← proveFollows q (← mkAppM ``at1 #[b, text]) (some (← mkAppM ``«public» #[b])))
  | _ => refuse m!"`{n}` has more than one input"

end Cleap.REP134
