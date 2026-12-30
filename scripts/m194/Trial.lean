import Names
import Cleap.Bridge.M194Stops
import Cleap.Bridge.AddRefRec

/-!
# One request, with today's message and with both searches in it (step M194)

`trial KEY TURN HOW "SIDES" e` has the form of step M182's, so that its requests can be asked here. `trial_under LIMIT KEY TURN "SIDES" e` does so with another heartbeat limit. Each side answers on a thread of its own and prints one line of JSON:
`today` is `#logic_neg_find`, and `both` the private copy.
-/

open Lean Meta Elab Command

namespace M194

open Cleap.Bridge
open Cleap.Bridge.M194Stops

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

/-- `NegFind.elabLogicNegFind` without an input to change, for the private copy. An end with both stops is an error, as in the command. -/
def both (e : Term) : CommandElabM Unit := do
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    Cleap.Meta.Atomic.atomically do
      liftTermElabM do
        let t ← respond (← NegShow.ask e NegFind.findCmd)
        match t.reply with
        | .done _ => logInfo (t.text NegFind.commandLimits)
        | .both .. => throwError "{NegFind.findCmd}: {t.text NegFind.commandLimits}"

def said (side : String) (limit : Option Nat) (e : Term) : CommandElabM Json := do
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  try withScope (fun s => { s with opts := (limit.map (maxHeartbeats.set s.opts)).getD s.opts }) do
    match side with
    | "today" => elabCommand (← `(command| #logic_neg_find $e))
    | "both" => both e
    | _ => throwError "no side {side}"
  catch x => logException x
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  return Json.mkObj [("us", toJson ((t1 - t0) / 1000)), ("beats", toJson (h1 - h0)), ("said", Json.arr texts.toArray)]

def trial (limit : Option Nat) (key : String) (sides : String) (e : Term) : CommandElabM Unit := do
  for side in sides.splitOn "," do
    let r ← alone (said side limit e)
    IO.println s!"TRIAL\t{((Json.mkObj [("key", key), ("side", side), ("limit", toJson limit)]).mergeObj r).compress}"

end M194

elab "trial " key:str _turn:num _how:ident sides:str e:term : command => M194.trial none key.getString sides.getString e
elab "trial_under " limit:num key:str _turn:num sides:str e:term : command => M194.trial (some limit.getNat) key.getString sides.getString e
