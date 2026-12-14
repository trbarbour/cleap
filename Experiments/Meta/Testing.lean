import Experiments.Meta.LogicDef

/-!
# Experiments.Meta.Testing: assertion commands for the experiment tests

Each command throws an error, failing the `--wfail` build, when its assertion does not hold.
-/

open Lean Elab Command Meta

namespace Exp.Meta

/-- The site numbers of all `Logic.choice` applications in `e`, in traversal order. -/
def choiceSites (e : Expr) : MetaM (Array Nat) := do
  let r ← IO.mkRef (#[] : Array Nat)
  e.forEach fun sub => do
    if sub.isAppOf ``Logic.choice && sub.getAppNumArgs == 4 then
      let args := sub.getAppArgs
      if h : 1 < args.size then
        match args[1].rawNatLit?, args[1].nat? with
        | some n, _ => r.modify (·.push n)
        | none, some n => r.modify (·.push n)
        | none, none => throwError "site number is not a literal: {args[1]}"
  r.get

/-- `#assert_choice_sites f n`: the skeleton of `f` has exactly `n` `Logic.choice`
applications, with pairwise distinct site numbers (X1). -/
elab "#assert_choice_sites " id:ident n:num : command => do
  let skel ← resolveLogicName id
  let some v := (← getEnv).find? skel |>.bind (·.value?) | throwError "no value for {skel}"
  let sites ← liftTermElabM <| choiceSites v
  unless sites.size == n.getNat do
    throwError "{skel}: expected {n.getNat} choice sites, found {sites}"
  unless (sites.toList.eraseDups.length == sites.size) do
    throwError "{skel}: site numbers are not distinct: {sites}"

/-- `#assert_skeleton f ↦ g`: `f` resolves to the skeleton `g`, and the skeleton map agrees
(X2). -/
elab "#assert_skeleton " id:ident " ↦ " target:ident : command => do
  let n ← resolveLogicName id
  unless n == target.getId do
    throwError "{id.getId} resolves to {n}, expected {target.getId}"
  let some pub := (skeletonExt.getState (← getEnv)).toList.find? (·.2 == n) |>.map (·.1)
    | throwError "{n} is not a recorded skeleton"
  logInfo m!"{pub} ↦ {n}"

end Exp.Meta
