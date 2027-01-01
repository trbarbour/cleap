import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M211Repair

/-!
# One request, as `#logic_neg_find` and as `#m211_find` answer it (step M211; PROTOCOL.md)

`m211_ask KEY [x] ROUNDS e` prints one line of JSON: both replies, with the line about input `x` if one is named, and the microseconds of each round. Which command is first changes from round to round. `measure.py` puts this file in front of the requests.
-/

open Lean Meta Elab Command
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M211

/-- `x` on a new thread, with a heartbeat count of its own, and its time. An error is a text too. -/
def alone (x : CommandElabM String) : CommandElabM (String × Nat) := do
  let (ctx, s) := (← read, ← get)
  let t0 ← IO.monoNanosNow
  let got ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun e => .userError s!"error at {e.getRef}") (prio := .dedicated))
  let us := ((← IO.monoNanosNow) - t0) / 1000
  match got with
  | .ok a => return (a, us)
  | .error e => return (s!"error: {e}", us)

def reply (now : Bool) (x : Option Name) (e : Term) : CommandElabM String :=
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      let input ← x.mapM fun x => return (x.toString, ← NegFind.Change.named a x)
      let r ← if now then NegFind.respond a (move := M211Repair.move) else NegFind.respond a
      match r, input with
      | .done r, some (name, i) => if now then M211Repair.replyText a name i r NegFind.commandLimits else M198Seek.replyText a name i r NegFind.commandLimits
      | .done r, none => return r.text
      | .both f s, _ => return M144Stops.bothText f s

elab "m211_ask " key:str x:(ident)? rounds:num e:term : command => do
  let x := x.map (·.getId)
  let mut texts : Array (Option String) := #[none, none]
  let mut times : Array (List Nat) := #[[], []]
  for k in List.range rounds.getNat do
    for now in if k % 2 = 0 then [false, true] else [true, false] do
      let (text, us) ← alone (reply now x e)
      let j := now.toNat
      if let some (some was) := texts[j]? then unless was = text do throwError "two texts: {was}\n{text}"
      texts := texts.set! j (some text)
      times := times.modify j (us :: ·)
  IO.println s!"M211\t{(Json.mkObj [("key", key.getString), ("before", toJson texts[0]!), ("now", toJson texts[1]!), ("us", toJson (times.toList.map List.reverse))]).compress}"

end M211
