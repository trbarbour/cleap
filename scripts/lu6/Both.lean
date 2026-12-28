import Cleap.Bridge.NegFindAll
open Lean Elab Command
/-- One line of JSON for each command: today's first or the trial's, by the turn. -/
elab "both_time " key:str turn:num t:term : command => do
  let old ← `(command| #logic_neg_find $t)
  let new ← `(command| #all_find $t)
  for (w, c) in (if turn.getNat % 2 = 0 then [("old", old), ("new", new)] else [("new", new), ("old", old)]) do
    let before := (← get).messages
    modify fun s => { s with messages := {} }
    let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
    try elabCommand c catch e => logException e
    let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
    let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
    modify fun s => { s with messages := before }
    IO.println s!"BOTH\t{(Json.mkObj [("key", key.getString), ("side", w), ("us", toJson ((t1 - t0) / 1000)), ("beats", toJson ((h1 - h0) / 1000)), ("said", Json.arr texts.toArray)]).compress}"
