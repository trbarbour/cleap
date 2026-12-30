import Names
import Cleap.Bridge.NegFind
import Cleap.Bridge.AddRefRec

/-!
# One request, as `#logic_neg_find` answers it (steps M194 and M194A)

`trial KEY TURN HOW "SIDE" e` has the form of step M182's, so that its requests can be asked here. `trial_under LIMIT KEY TURN "SIDE" e` does so with another heartbeat limit. The reply is computed on a thread of its own and printed as one line of JSON.
`now` is the command. Step M194's records have two sides, `today` and `both`: the command before step M194A, and the private copy that became the command.
-/

open Lean Meta Elab Command

namespace M194

open Cleap.Bridge

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def said (limit : Option Nat) (e : Term) : CommandElabM Json := do
  modify fun s => { s with messages := {} }
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  try withScope (fun s => { s with opts := (limit.map (maxHeartbeats.set s.opts)).getD s.opts }) do
    elabCommand (← `(command| #logic_neg_find $e))
  catch x => logException x
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  return Json.mkObj [("us", toJson ((t1 - t0) / 1000)), ("beats", toJson (h1 - h0)), ("said", Json.arr texts.toArray)]

def trial (limit : Option Nat) (key : String) (side : String) (e : Term) : CommandElabM Unit := do
  -- Outside of `said`, whose errors are replies of the command and are recorded as such.
  unless side = "now" do throwError "no side {side}: since step M194A only the command itself can be asked, as `now`"
  let r ← alone (said limit e)
  IO.println s!"TRIAL\t{((Json.mkObj [("key", key), ("side", side), ("limit", toJson limit)]).mergeObj r).compress}"

end M194

elab "trial " key:str _turn:num _how:ident side:str e:term : command => M194.trial none key.getString side.getString e
elab "trial_under " limit:num key:str _turn:num side:str e:term : command => M194.trial (some limit.getNat) key.getString side.getString e
