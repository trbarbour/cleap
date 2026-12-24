import Cleap.Bridge.AuditAllImports
import Cleap.Bridge.I26Emit

/-!
Step I26 (doc/TASK-LEAN-AFTER-476.md): the trial on every generated typing context of the library. By hand, after `lake build`:

    lake env lean scripts/i26/census.lean

For each generated `q.ctxR` the trial reads the table and proves `FlatCtx q.ctx` by both of its routes, for the kernel alone. The answer is
compared with production's: is there a `q.ctx_flat`, and on which axioms? The environment is left as it was.
-/

open Lean Meta Elab Command
open Cleap.Bridge.I26Emit

namespace Cleap.I26.Census

def axiomsIn (env : Environment) (n : Name) : CommandElabM (List Name) := liftCoreM <| withEnv env do
  return ((← collectAxioms n).qsort Name.lt).toList

/-- The first words of a refusal, without its site and names. -/
def kind (s : String) : String :=
  if (s.splitOn "whose sites are not in this table").length > 1 then "calls another definition"
  else if (s.splitOn "calls itself").length > 1 then "calls itself"
  else if (s.splitOn "product type").length > 1 then "has a product"
  else s

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut outcomes : Std.HashMap String Nat := {}
  let mut most := 0
  let mut time := 0
  let mut other : Array String := #[]
  for ctxR in Cleap.Meta.generatedExt.getState env do
    let .str q "ctxR" := ctxR | continue
    let flat := q ++ `ctx_flat
    let typed := (Cleap.Meta.typedExt.getState env).contains (q ++ `L)
    let query ← match env.find? (q ++ `L) with
      | none => pure false
      | some c => liftTermElabM <| forallTelescopeReducing c.type fun xs _ => do
        let tys ← xs.mapM fun x => inferType x
        return tys == #[mkConst ``Nat] || tys == #[mkConst ``Nat, mkConst ``KicsLean.Supply]
    let answer : Except String Table ← liftTermElabM do
      try let t ← readTable ctxR; t.require; return .ok t catch e => return .error (← e.toMessageData.toString)
    let trial ← match answer with
      | .error why => pure (kind why)
      | .ok t => do
        let ty := mkApp (mkConst ``KicsLean.FlatCtx) (mkConst (q ++ `ctx))
        for proof in [← liftTermElabM (proofBySites ctxR t), proofByValues ctxR t.bound] do
          let start ← IO.monoNanosNow
          match env.addDeclCore 0 0 (.thmDecl { name := `i26 ++ flat, levelParams := [], type := ty, value := proof }) none with
          | .error e => throwError "the kernel refuses {q}: {e.toMessageData (← getOptions)}"
          | .ok env' =>
            time := time + ((← IO.monoNanosNow) - start)
            if env.contains flat then
              let (mine, theirs) := (← axiomsIn env' (`i26 ++ flat), ← axiomsIn env flat)
              unless mine == theirs do other := other.push s!"{q}: {mine} and {theirs}"
        most := max most t.bound
        pure "flat"
    let line := s!"{if query then "query" else "function"}, production: {if typed then "typed" else "not typed"}, {if env.contains flat then "has ctx_flat" else "no ctx_flat"}; trial: {trial}"
    outcomes := outcomes.insert line (outcomes.getD line 0 + 1)
  for (line, n) in outcomes.toArray.qsort fun a b => a.2 > b.2 do IO.println s!"{n} × {line}"
  IO.println s!"at most {most} sites; both proofs of all flat contexts: {time / 1000000} ms in the kernel"
  IO.println s!"other axioms than production's: {other}"

end Cleap.I26.Census
