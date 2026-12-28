import Names
import Cleap.Bridge.NegFind
import Cleap.Bridge.M145Equal

/-!
# The two question commands, and what they were before step M143A

`trial KEY TURN HOW "SIDES" e` asks each side for the answer `e` and prints one line of JSON for each. `TURN` says which side is first. `HOW` is `alone`, on a thread of its own, or `here`, on the thread of the file, as a user has it.

The sides for `#logic_neg_find`: `before`, `totals` (step M143 alone), `reasons` (M144 alone), `limits` (M145 alone), `four` (these three together) and `now`, the command, which has no longer limits. `again` is `before` once more, so that the noise can be seen. For `#logic_neg_show`: `last` has the names after the record, as before, and `first` before it (M146).
Both have the new check by the kernel, and say in which part they stopped. `show` is the command itself.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegShow

namespace M143A

def findCmd : Name := `«#logic_neg_find»

/-- `x` for the answer `e`, as in the commands. -/
def asked (cmd : Name) (e : Term) (x : Asked → MetaM Unit) : CommandElabM Unit :=
  withScope (fun s => { s with opts := options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    liftTermElabM do x (← ask e cmd)

/-- `NegShow.answerText` in parts, with the names first or last. An error begins with the part it was in. -/
def parts (first : Bool) (a : Asked) : MetaM String := do
  let part {α : Type} (name : String) (x : MetaM α) : MetaM α := tryCatchRuntimeEx x fun e => do throwError "while {name}: {((← e.toMessageData.toString).splitOn "\n").head!}"
  let settled ← tryCatchRuntimeEx a.settle? fun _ => return none
  let names := part "names" (NegTableGen.operandNames a.type.getAppArgs)
  if first then
    let ops ← names
    return (← part "record" (a.record settled)).text ops
  let r ← part "record" (a.record settled)
  return r.text (← names)

/-- The rows for a total, with the limits and the table's part of before. -/
def totals (a : Asked) : MetaM NegFind.Reply := do
  match ← NegFind.withShare 4 (NegFind.answer (fun _ => pure ()) a NegFind.limits).run with
  | .ok d => return .direct d
  | .error f =>
    let settled ← tryCatchRuntimeEx (do if let some s ← a.settle? then return some s else M115Parts.mix? a) fun _ => return none
    return .table f.why (← NegTableGen.operandNames a.type.getAppArgs) (← a.record settled)

/-- Step M145's: 1,024 bits everywhere. -/
def even : M92Joint.Limits := M145Equal.wider NegFind.limits 1024 1024

def side (s : String) (e : Term) : CommandElabM Unit := do
  match s with
  | "before" | "again" => asked findCmd e fun a => do logInfo (← NegFind.reply a).text
  | "limits" => asked findCmd e fun a => do logInfo (← NegFind.reply a even).text
  | "four" => asked findCmd e fun a => do (← NegFind.respond a even).say findCmd
  | "totals" => asked findCmd e fun a => do logInfo (← totals a).text
  | "reasons" => elabCommand (← `(command| #m144_find $e))
  | "now" => elabCommand (← `(command| #logic_neg_find $e))
  | "show" => elabCommand (← `(command| #logic_neg_show $e))
  | "last" => asked NegTableGen.showCmd e fun a => do logInfo (← parts false a)
  | "first" => asked NegTableGen.showCmd e fun a => do logInfo (← parts true a)
  | _ => throwError "no side {s}"

/-- What the thread had used before, in thousands of heartbeats, and what a side costs and says. The state is as before. -/
def said (s : String) (e : Term) : CommandElabM (Nat × M146.Cost × List (Bool × String)) := do
  let before ← get
  let start ← IO.getNumHeartbeats
  modify fun s => { s with messages := {} }
  let (_, cost) ← M146.timed (try side s e catch x => logException x)
  let texts ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString)
  set before
  return (start / 1000, cost, texts)

end M143A

elab "trial " key:str turn:num how:ident sides:str e:term : command => do
  let sides := sides.getString.splitOn ","
  let k := turn.getNat % sides.length
  for s in sides.drop k ++ sides.take k do
    let (start, cost, texts) ← if how.getId == `alone then M146.alone (M143A.said s e) else M143A.said s e
    let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
    IO.println s!"TRIAL\t{(Json.mkObj [("key", key.getString), ("side", s), ("turn", turn.getNat), ("start", toJson start), ("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"
