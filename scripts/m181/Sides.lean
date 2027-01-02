import Cleap.Bridge.M181First
import Named
import Names

/-!
# Step M181: the two commands side by side

`trial KEY TURN HOW "SIDES" e` has the form of `scripts/m143a/Trial.lean`, so that step's program writes the files. The sides are `now`, the command, and `new`, with the quick look first.
`looked KEY e`: how many unknowns and rows each search of the request has, and what the look and the search find there, and how long each takes by itself.
`pressed KEY LIMIT e`: what both commands say with that heartbeat limit, each on a thread of its own.
-/

namespace M181

open Lean Meta Elab
open Cleap.Bridge
open Cleap.Bridge.M181First (quick)

def side (s : String) (e : Term) : Command.CommandElabM Unit := do
  match s with
  | "now" => Command.elabCommand (← `(command| #logic_neg_find $e))
  | "new" => Command.elabCommand (← `(command| #m181_find $e))
  | _ => throwError "no side {s}"

/-- What a side says and costs. The state is as before. -/
def said (s : String) (e : Term) : Command.CommandElabM (M146.Cost × List (Bool × String)) := do
  let before ← get
  modify fun s => { s with messages := {} }
  let (_, cost) ← M146.timed (try side s e catch x => logException x)
  let texts ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString)
  set before
  return (cost, texts)

elab "looked " key:str e:term : command => Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  let parts : List (Nat × List LeastPoint.Con) ← Cleap.Meta.Atomic.atomically do Command.liftTermElabM do
    match ← NegFind.problem (← NegShow.ask e NegFind.findCmd) with
    | .ok (.plain p _) => return [(p.names.length, p.rows)]
    | .ok (.choice _ _ _ ws _) => return ws.map fun w => (w.names.length, w.rows)
    | .error _ => return []
  let said ← parts.mapM fun (n, gs) => do
    let (y, a) ← M146.timed (Command.liftTermElabM (M146.force fun _ => quick n gs))
    let ((found, _), b) ← M146.timed (Command.liftTermElabM (M146.force fun _ => M174Divide.look n gs NegFind.commandLimits ()))
    let old := match found with | .yes y => toJson y | .no _ => "no" | .stopped _ => "stopped"
    return Json.mkObj [("unknowns", n), ("rows", gs.length), ("seen", match y with | some y => toJson y | none => .null), ("found", old), ("look us", a.micros), ("search us", b.micros)]
  IO.println s!"LOOKED\t{(Json.mkObj [("key", key.getString), ("parts", Json.arr said.toArray)]).compress}"

open Command in
elab "pressed " key:str limit:num e:term : command => do
  for (side, c) in [("now", ← `(command| #logic_neg_find $e)), ("new", ← `(command| #m181_find $e))] do
    let (cost, texts) ← M146.said c limit.getNat
    let text := "\n".intercalate (texts.map (·.2))
    IO.println s!"PRESSED\t{(Json.mkObj [("key", key.getString), ("limit", limit.getNat), ("side", side), ("error", texts.any (·.1)), ("beats", toJson cost.beats), ("text", text)]).compress}"

end M181

open Lean in
elab "trial " key:str turn:num _how:ident sides:str e:term : command => do
  let sides := sides.getString.splitOn ","
  let k := turn.getNat % sides.length
  for s in sides.drop k ++ sides.take k do
    let (cost, texts) ← M146.alone (M181.said s e)
    let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
    IO.println s!"TRIAL\t{(Json.mkObj [("key", key.getString), ("side", s), ("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"
