import Cleap.Bridge.M178Find

/-!
# Step M178: both commands on one request, as data

`m178_time KEY REPEATS e`: what `#logic_neg_find` and `#m178_find` say of the request `e`, with milliseconds and thousands of heartbeats. They take turns, and the first turn isn't counted. `measure.py` writes the files that use it.
-/

namespace M178

open Lean Meta Elab Command
open Cleap.Bridge

/-- `x` with a count of heartbeats of its own. An error is its text. -/
def timed (x : MetaM String) : MetaM (String × Json) := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let said ← tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with initHeartbeats := h0 }) (withNewMCtxDepth x)) fun e => return s!"error: {← e.toMessageData.toString}"
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  return (said, .arr #[toJson ((t1 - t0) / 1000), toJson ((h1 - h0) / 1000)])

/-- What `#m178_find` says: its own reply, and after an open one the table's. -/
def whole (a : NegShow.Asked) : MetaM String := do
  let r ← M178Find.fast a
  match r.first? with
  | none => return r.text
  | some f => return s!"{r.text}\n---\n{(← M144Stops.after (fun _ => pure ()) a (.error f)).text}"

elab "m178_time " key:str n:num e:term : command =>
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do liftTermElabM do
    let ways : List (String × (NegShow.Asked → MetaM String)) := [("find", fun a => return (← NegFind.respond a).text), ("fast", fun a => return (← M178Find.fast a).text), ("choice", whole)]
    let mut runs : Array Json := #[]
    let mut texts : List (String × String) := []
    for k in [0:n.getNat + 1] do
      for (w, f) in (if k % 2 = 0 then ways else ways.reverse) do
        let (said, cost) ← timed do f (← (NegShow.ask e NegFind.findCmd).run')
        if let some old := texts.lookup w then
          unless old = said do throwError "{key.getString}, {w}: another reply in turn {k}:\n{said}\n{old}"
        else texts := (w, said) :: texts
        if k > 0 then runs := runs.push (.arr #[w, cost])
    let j := Json.mkObj [("key", key.getString), ("texts", .mkObj (texts.map fun (w, t) => (w, toJson t))), ("runs", .arr runs)]
    IO.println s!"M178 {j.compress}"

end M178
