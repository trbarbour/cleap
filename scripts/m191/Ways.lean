import Cleap.Bridge.M6Client
import Cleap.Bridge.M7Client
import Cleap.Bridge.M8Client
import Cleap.Bridge.M9Client
import Cleap.Bridge.M10Client
import Cleap.Bridge.M11Client
import Cleap.Bridge.M13Client
import Cleap.Bridge.M15Client
import Cleap.Bridge.M38Client
import Cleap.Bridge.M177Client
import Cleap.Bridge.M180Client
import Cleap.Bridge.M191Client

/-!
# What the alternatives exclude, for the count (step M191; PROTOCOL.md)

`m191_ask KEY e` prints one JSON line for the table's answer `e`: the kinds of its evidence, the explanation as it is printed, and what is said when one piece of evidence is missing or one is there twice.
`m191_cycle KEY e` says whether a cycle of a query without a choice comes down to one sum.
`m191_time KEY ROUNDS e` prints the times of the reply and of the explanation.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.M191Explain

namespace M191

/-- The kinds of evidence, one for each alternative, or the one of the query. -/
def kinds (a : NegShow.Asked) : MetaM (List String) := do
  let status ← mkAppM ``M65Reply.Reply.status #[← a.shown]
  let cert? ← if a.isValue then do
      match ← NegFind.read? (NegTable.Status ValRule.libXV.Cert ValRule.libXV.Root) status with
      | some (.certified c _) => pure (some c)
      | _ => pure none
    else do
      let some ty ← NegFind.read? Cleap.Source.Ty (← whnf a.type).getAppArgs[1]! | throwError "no type"
      match ← NegFind.read? (NegTable.AnyStatus ValRule.libXV.Cert ValRule.libXV.Root (Cleap.Source.Val ty)) status with
      | some (.absent c) => pure (some c)
      | _ => pure none
  return match cert? with
    | none => []
    | some c => match certsOf c with
      | some cs => cs.map fun c => M177Convert.formOf (.inr c.cert)
      | none => ["whole " ++ M177Convert.formOf c]

def said (a : NegShow.Asked) (change : List ValRule.LineCert → List ValRule.LineCert) : MetaM String := do
  match ← explained a change with
  | .ok x => return x.text
  | .error w => return w.text

elab "m191_ask " key:str e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e
      let ks ← kinds a
      let main ← explanation a
      let (missing, twice) ← if main.startsWith "how much is excluded:" then do pure (← said a (·.dropLast), ← said a fun cs => cs ++ cs.take 1) else pure ("", "")
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("kinds", toJson ks), ("said", main), ("missing", missing), ("twice", twice)])]).compress}"

/-- The same evidence, read as the only alternative's. -/
elab "m191_cycle " key:str e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e
      let (env, body) := (← a.env, ← a.body)
      let status ← mkAppM ``M65Reply.Reply.status #[← a.shown]
      let cert ← if a.isValue then do
          let some (.certified c _) ← NegFind.read? (NegTable.Status ValRule.libXV.Cert ValRule.libXV.Root) status | throwError "no evidence"
          pure c
        else do
          let some ty ← NegFind.read? Cleap.Source.Ty (← whnf a.type).getAppArgs[1]! | throwError "no type"
          let some (.absent c) ← NegFind.read? (NegTable.AnyStatus ValRule.libXV.Cert ValRule.libXV.Root (Cleap.Source.Val ty)) status | throwError "no evidence"
          pure c
      let .inr (.guardsCycle _ is) := cert | throwError "no cycle"
      let some (n, gs) ← NegFind.read? (Nat × List LeastPoint.Con) (← mkAppM ``LeastPoint.system #[← mkAppM ``SumFibre.numIx #[env], mkRawNatLit 0, body]) | throwError "no guards"
      let ok ← match M191Parts.cycleTree n gs is with
        | .error _ => pure "no sum"
        | .ok t => do
          let yes := mkConst ``true
          let b ← mkAppM ``M177Tree.guardsOk #[env, body, toExpr t]
          pure (if (← NegFind.confirms? { statement := ← mkEq b yes, proof := ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq b yes) }).isNone then "sum" else "refused")
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("cycle", ok)])]).compress}"

def timed {α : Type} (x : TermElabM α) : TermElabM Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← x
  return ((← IO.monoNanosNow) - t0) / 1000

elab "m191_time " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let mut plain := []
      let mut more := []
      for _ in List.range rounds.getNat do
        plain := (← timed (NegShow.answerText e)) :: plain
        let a ← NegShow.ask e
        more := (← timed do explanation a) :: more
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("plainUs", toJson plain), ("moreUs", toJson more)])]).compress}"

end M191
