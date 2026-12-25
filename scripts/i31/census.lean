import Cleap.Bridge.AuditAllImports
import Cleap.Bridge.I31Emit

/-!
Step I31 (doc/TASK-LEAN-PARALLEL-501.md): the walk on every generated typing context of the library. By hand, after `lake build`:

    lake env lean scripts/i31/census.lean

For each generated `q.ctxR` it asks `decideFlat`, compares the answer with whether production has a `q.ctx_flat`, and compares the axioms. The
kernel's time for the proof by the walk stands beside that for I26's proof without the list. The environment is left as it was.
-/

open Lean Meta Elab Command
open Cleap.Bridge.I26Emit Cleap.Bridge.I31Emit

namespace Cleap.I31.Census

def axiomsIn (env : Environment) (n : Name) : CommandElabM (List Name) := liftCoreM <| withEnv env do
  return ((← collectAxioms n).qsort Name.lt).toList

/-- The kind of an answer, without its site and names. -/
def kind : Answer → String
  | .flat _ => "flat, proved"
  | .notFlat .. => "not flat, proved"
  | .unread why =>
    if (why.splitOn "whose sites are not in this table").length > 1 then "no proof: it calls another definition"
    else if (why.splitOn "calls itself").length > 1 then "no proof: it calls itself"
    else s!"no proof: {why}"
  | a => a.kind

/-- The kernel's time in nanoseconds for a proof, which it must accept, and the environment with it. -/
def check (type proof : Expr) : CommandElabM (Nat × Environment) := do
  let env ← getEnv
  let start ← IO.monoNanosNow
  match env.addDeclCore 0 0 (.thmDecl { name := `i31.proof, levelParams := [], type, value := proof }) none with
  | .ok env => return ((← IO.monoNanosNow) - start, env)
  | .error e => throwError (e.toMessageData (← getOptions))

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut outcomes : Std.HashMap String Nat := {}
  let mut walk := 0
  let mut values := 0
  let mut slower := 0
  let mut other : Array String := #[]
  for ctxR in Cleap.Meta.generatedExt.getState env do
    let .str q "ctxR" := ctxR | continue
    let flat := q ++ `ctx_flat
    let typed := (Cleap.Meta.typedExt.getState env).contains (q ++ `L)
    let answer ← liftTermElabM (decideFlat ctxR (q ++ `ctx))
    if let .flat proof := answer then
      let type := mkApp (mkConst ``KicsLean.FlatCtx) (mkConst (q ++ `ctx))
      let (mine, env') ← check type proof
      let (theirs, _) ← check type (proofByValues ctxR (← liftTermElabM (readTable ctxR)).bound)
      walk := walk + mine
      values := values + theirs
      if mine > theirs then slower := slower + 1
      if env.contains flat then
        let (mine, theirs) := (← axiomsIn env' `i31.proof, ← axiomsIn env flat)
        unless mine == theirs do other := other.push s!"{q}: {mine} and {theirs}"
    let line := s!"production: {if typed then "typed" else "not typed"}, {if env.contains flat then "has ctx_flat" else "no ctx_flat"}; walk: {kind answer}"
    outcomes := outcomes.insert line (outcomes.getD line 0 + 1)
  for (line, n) in outcomes.toArray.qsort fun a b => a.2 > b.2 do IO.println s!"{n} × {line}"
  IO.println s!"all flat contexts in the kernel: the walk {walk / 1000000} ms, by values {values / 1000000} ms; the walk was slower on {slower}"
  IO.println s!"other axioms than production's: {other}"

end Cleap.I31.Census
