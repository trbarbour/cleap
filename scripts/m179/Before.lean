import Cleap.Bridge.M179Find
import Named
import Names

/-!
# Step M179: step M143A's recorded requests asked in both ways

`trial KEY TURN HOW "SIDES" e` has the form of `scripts/m143a/Trial.lean`, so that step's program writes the files. The sides are `before`, which is `#logic_neg_find`, and `now`, which is `#m179_find`.
-/

namespace M179

open Lean Meta Elab

def side (s : String) (e : Term) : Command.CommandElabM Unit := do
  match s with
  | "now" => Command.elabCommand (← `(command| #m179_find $e))
  | "before" => Command.elabCommand (← `(command| #logic_neg_find $e))
  | _ => throwError "no side {s}"

/-- What a side says and costs. The state is as before. -/
def said (s : String) (e : Term) : Command.CommandElabM (M146.Cost × List (Bool × String)) := do
  let before ← get
  modify fun s => { s with messages := {} }
  let (_, cost) ← M146.timed (try side s e catch x => logException x)
  let texts ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString)
  set before
  return (cost, texts)

end M179

open Lean in
elab "trial " key:str turn:num _how:ident sides:str e:term : command => do
  let sides := sides.getString.splitOn ","
  let k := turn.getNat % sides.length
  for s in sides.drop k ++ sides.take k do
    let (cost, texts) ← M146.alone (M179.said s e)
    let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
    IO.println s!"TRIAL\t{(Json.mkObj [("key", key.getString), ("side", s), ("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"
