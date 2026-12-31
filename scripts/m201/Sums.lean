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
import Cleap.Bridge.M201Client
import Cleap.Bridge.M201Explain

/-!
# What is excluded where an alternative's result is a sum, for the count (step M201; PROTOCOL.md)

`m201_ask KEY e` prints one JSON line for the table's answer `e`: the kinds of its evidence, step M191's words, this step's, and what is said when one piece of evidence is missing or one is there twice.
`m201_time KEY ROUNDS e` prints the times of the reply, of step M191's explanation and of this one, in turn.
-/

open Lean Meta Elab Command
open Cleap.Bridge

namespace M201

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
    | some c => match M191Explain.certsOf c with
      | some cs => cs.map fun c => M177Convert.formOf (.inr c.cert)
      | none => ["whole " ++ M177Convert.formOf c]

def before (a : NegShow.Asked) : MetaM String := do
  match ← M191Explain.explained a with
  | .ok x => return x.text
  | .error w => return w.text

def said (a : NegShow.Asked) (change : List M201Sum.Evidence → List M201Sum.Evidence) : MetaM String := do
  match ← M201Explain.explained a change with
  | .ok x => return x.text
  | .error w => return w

elab "m201_ask " key:str e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e
      let (old, new) := (← before a, ← M201Explain.choiceText a)
      let (missing, twice) ← if old != new && new.startsWith "how much is excluded:" then do pure (← said a (·.dropLast), ← said a fun cs => cs ++ cs.take 1) else pure ("", "")
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("kinds", toJson (← kinds a)), ("before", old), ("said", new), ("missing", missing), ("twice", twice)])]).compress}"

def timed {α : Type} (x : TermElabM α) : TermElabM Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← x
  return ((← IO.monoNanosNow) - t0) / 1000

elab "m201_time " key:str rounds:num e:term : command => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let mut plain := []
      let mut old := []
      let mut new := []
      for _ in List.range rounds.getNat do
        plain := (← timed (NegShow.answerText e)) :: plain
        let a ← NegShow.ask e
        old := (← timed do before a) :: old
        let a ← NegShow.ask e
        new := (← timed do M201Explain.choiceText a) :: new
      IO.println s!"M191\t{(Json.mkObj [("key", key.getString), ("reply", Json.mkObj [("plainUs", toJson plain), ("oldUs", toJson old), ("newUs", toJson new)])]).compress}"

end M201
