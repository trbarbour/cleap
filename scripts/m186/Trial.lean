import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M186Shares

/-!
# One request, with what each part spends (step M186)

`m186 KEY LIMIT "SIDES" e` answers for `e` under a heartbeat limit (0 for none), each side on a thread of its own, and prints one line of JSON for each. The sides: `command` is `#logic_neg_find` itself, `equal` the private copy with equal parts, the command's until step M186A,
and `remaining` with all that is left, the command's since then.
-/

open Lean Meta Elab Command

namespace M186

open Cleap.Bridge Cleap.Bridge.M186Policy Cleap.Bridge.M186Shares

def json (c : Cost) : Json := Json.mkObj [("piece", match c.piece with | .way i => s!"way {i}" | .joint => "joint" | .single i => s!"single {i}" | .table => "table"), ("allowed", toJson c.allowed), ("used", toJson c.used),
  ("us", toJson c.micros), ("kernel", toJson c.kernel), ("kernelAllowed", toJson c.kernelAllowed), ("ended", c.ended)]

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def body (notes : IO.Ref (Array Cost)) (side : String) (e : Term) : CommandElabM Unit := do
  let policy ← match side with
    | "command" => elabCommand (← `(command| #logic_neg_find $e)); return
    | "equal" => pure equal
    | "remaining" => pure remaining
    | _ => throwError "no side {side}"
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    Cleap.Meta.Atomic.atomically do
      liftTermElabM do (← respond policy (fun c => notes.modify (·.push c)) (← NegShow.ask e NegFind.findCmd)).say NegFind.findCmd

def said (side : String) (limit : Nat) (e : Term) : CommandElabM Json := do
  let notes ← IO.mkRef #[]
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  try withScope (fun s => { s with opts := maxHeartbeats.set s.opts limit }) (body notes side e) catch x => logException x
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  return Json.mkObj [("us", toJson ((t1 - t0) / 1000)), ("beats", toJson (h1 - h0)), ("parts", Json.arr ((← notes.get).map json)), ("said", Json.arr texts.toArray)]

end M186

open M186 in
elab "m186 " key:str limit:num sides:str e:term : command => do
  for side in sides.getString.splitOn "," do
    let r ← alone (said side limit.getNat e)
    IO.println s!"M186\t{((Json.mkObj [("key", key.getString), ("limit", toJson limit.getNat), ("side", side)]).mergeObj r).compress}"
