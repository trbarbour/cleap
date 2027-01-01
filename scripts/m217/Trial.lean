import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M217Reply

/-!
# One request, with the second reading made in several ways (step M217; PROTOCOL.md)

`m217_ask KEY [x] ROUNDS "SIDES" e` prints one line of JSON: for each side its reply, with the line about input `x` if one is named, and the microseconds of each round. The sides are those of `M217Reply.How`, and `self` is `slow` once more. Each round starts with another side, and every second one goes backwards.
-/

open Lean Meta Elab Command
open Cleap.Std (N)
open Cleap.Bridge Cleap.Bridge.NegTable

namespace M217

def how : String → CommandElabM M217Reply.How
  | "slow" | "self" => return .slow
  | "quick" => return .quick
  | "tested" => return .tested
  | "never" => return .never
  | s => throwError "no side {s}"

/-- `x` on a new thread, with a heartbeat count of its own, and its time. An error is a text too. -/
def alone (x : CommandElabM String) : CommandElabM (String × Nat) := do
  let (ctx, s) := (← read, ← get)
  let t0 ← IO.monoNanosNow
  let got ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun e => .userError s!"error at {e.getRef}") (prio := .dedicated))
  let us := ((← IO.monoNanosNow) - t0) / 1000
  match got with
  | .ok a => return (a, us)
  | .error e => return (s!"error: {e}", us)

def reply (side : String) (x : Option Name) (e : Term) : CommandElabM String := do
  let how ← how side
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e NegFind.findCmd
      M217Reply.say how a (← x.mapM fun x => return (x.toString, ← NegFind.Change.named a x))

elab "m217_ask " key:str x:(ident)? rounds:num sides:str e:term : command => do
  let sides := sides.getString.splitOn " "
  let mut texts : List (String × String) := []
  let mut times : List (String × List Nat) := sides.map (·, [])
  for k in List.range rounds.getNat do
    let j := k % sides.length
    let order := sides.drop j ++ sides.take j
    for s in if k % 2 = 0 then order else order.reverse do
      let (text, us) ← alone (reply s (x.map (·.getId)) e)
      match texts.lookup s with
      | some was => unless was = text do throwError "two texts: {was}\n{text}"
      | none => texts := (s, text) :: texts
      times := times.map fun (t, l) => if t = s then (t, l ++ [us]) else (t, l)
  let sides := texts.map fun (s, text) => (s, Json.mkObj [("text", text), ("us", toJson ((times.lookup s).getD []))])
  IO.println s!"M217\t{(Json.mkObj [("key", key.getString), ("sides", Json.mkObj sides)]).compress}"

end M217
