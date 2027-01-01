import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M220Spare

/-!
# One request, with what each part spends (step M197)

`m197 KEY LIMIT "SIDES" e` answers for `e` under a heartbeat limit (0 for none), each side on a thread of its own, and prints one line of JSON for each. The sides: `command` is `#logic_neg_find` itself, `left` the private copy with the command's rule for the check of a found result, and
`share` with this step's. `spare` is step M220's. From step M193's file.
-/

open Lean Meta Elab Command

namespace M197

open Cleap.Bridge Cleap.Bridge.M197Found

def json (c : Cost) : Json := Json.mkObj [("piece", match c.piece with | .search i => s!"search {i}" | .found i => s!"found {i}" | .joint => "joint" | .reading => "reading" | .single i => s!"single {i}" | .table => "table"), ("all", toJson c.all), ("allowed", toJson c.allowed), ("used", toJson c.used),
  ("us", toJson c.micros), ("kernel", toJson c.kernel), ("kernelAllowed", toJson c.kernelAllowed), ("ended", c.ended)]

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def body (notes : IO.Ref (Array Cost)) (side : String) (e : Term) : CommandElabM Unit := do
  let allowance ← match side with
    | "command" => elabCommand (← `(command| #logic_neg_find $e)); return
    | "left" => pure left.rule
    | "share" => pure share.rule
    | "spare" => pure M220Spare.spare
    | _ => throwError "no side {side}"
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    Cleap.Meta.Atomic.atomically do
      liftTermElabM do (← respond allowance (fun c => notes.modify (·.push c)) (← NegShow.ask e NegFind.findCmd)).say NegFind.findCmd

def said (side : String) (limit : Nat) (e : Term) : CommandElabM Json := do
  let notes ← IO.mkRef #[]
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  try withScope (fun s => { s with opts := maxHeartbeats.set s.opts limit }) (body notes side e) catch x => logException x
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  return Json.mkObj [("us", toJson ((t1 - t0) / 1000)), ("beats", toJson (h1 - h0)), ("parts", Json.arr ((← notes.get).map json)), ("said", Json.arr texts.toArray)]

end M197

open M197 in
elab "m197 " key:str limit:num sides:str e:term : command => do
  for side in sides.getString.splitOn "," do
    let r ← alone (said side limit.getNat e)
    IO.println s!"M197\t{((Json.mkObj [("key", key.getString), ("limit", toJson limit.getNat), ("side", side)]).mergeObj r).compress}"
