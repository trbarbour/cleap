import Trial

/-!
# One request, with what each part spends, and with no check at all (step M228)

`m228 KEY LIMIT "SIDES" e` is step M197's `m197` with one more side: `none`, where a found result is never checked. So it says at which limits the table would have an answer if the fast way spent nothing on checks.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.M197Found

namespace M228

/-- The rules of this step by name. `command` is `#logic_neg_find` itself. -/
def rule? : String → Option Rule
  | "none" => some fun _ _ _ _ _ _ _ => 0
  | "share" => some share.rule
  | "spare" => some M220Spare.spare
  | _ => none

def body (notes : IO.Ref (Array Cost)) (side : String) (e : Term) : CommandElabM Unit := do
  if side = "command" then elabCommand (← `(command| #logic_neg_find $e)); return
  let some r := rule? side | throwError "no side {side}"
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    Cleap.Meta.Atomic.atomically do
      liftTermElabM do (← respond r (fun c => notes.modify (·.push c)) (← NegShow.ask e NegFind.findCmd)).say NegFind.findCmd

def said (side : String) (limit : Nat) (e : Term) : CommandElabM Json := do
  let notes ← IO.mkRef #[]
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  try withScope (fun s => { s with opts := maxHeartbeats.set s.opts limit }) (body notes side e) catch x => logException x
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  return Json.mkObj [("us", toJson ((t1 - t0) / 1000)), ("beats", toJson (h1 - h0)), ("parts", Json.arr ((← notes.get).map M197.json)), ("said", Json.arr texts.toArray)]

end M228

open M228 in
elab "m228 " key:str limit:num sides:str e:term : command => do
  for side in sides.getString.splitOn "," do
    let r ← M197.alone (said side limit.getNat e)
    IO.println s!"M228\t{((Json.mkObj [("key", key.getString), ("limit", toJson limit.getNat), ("side", side)]).mergeObj r).compress}"
