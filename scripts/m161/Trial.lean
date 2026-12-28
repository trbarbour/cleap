import Names
import Cleap.Bridge.M161Last

/-!
# `#logic_neg_find` with 1,024 bits for the last sum, beside the command (step M161)

`trial KEY TURN HOW "SIDES" e` has the form of step M143A's, so that its requests can be asked here. Each side answers for `e`, on a thread of its own, and prints one line of JSON. `TURN` says which side is first. `trial_under LIMIT KEY TURN "SIDES" e` does so with another heartbeat limit.

The sides: `now` is the command's function with its own limits, `again` the same once more, for the noise, and `last` the same function with `M161Last.lastOnly`. A line has the time at which each stage began. **The stage `check` is reading the result and the kernel's check of what the message says.** A stage of the table begins only if the fast way gave no answer.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegShow

namespace M161

def findCmd : Name := `«#logic_neg_find»

def limitsOf : String → CommandElabM M92Joint.Limits
  | "now" | "again" => return NegFind.limits
  | "last" => return M161Last.lastOnly
  | s => throwError "no side {s}"

/-- The body of `#logic_neg_find`, with other limits and with a note of when each stage begins. -/
def find (lim : M92Joint.Limits) (marks : IO.Ref (Array (String × Nat))) (e : Term) : CommandElabM Unit :=
  withScope (fun s => { s with opts := options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    liftTermElabM do
      let watch : M144Stops.Watch := fun s => do marks.modify (·.push (s!"{repr s}".splitOn "." |>.getLast!, ← IO.monoNanosNow))
      (← NegFind.respond (← ask e findCmd) lim (watch := watch)).say findCmd

def said (s : String) (limit : Option Nat) (e : Term) : CommandElabM Json := do
  let before ← get
  let marks ← IO.mkRef #[]
  let lim ← limitsOf s
  modify fun s => { s with messages := {} }
  let start ← IO.monoNanosNow
  let run : CommandElabM Unit := try find lim marks e catch x => logException x
  let (_, cost) ← M146.timed (match limit with
    | none => run
    | some k => withScope (fun s => { s with opts := maxHeartbeats.set s.opts k }) run)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  set before
  let marks := (← marks.get).map fun (s, t) => Json.arr #[toJson s, toJson ((t - start) / 1000)]
  return Json.mkObj [("us", toJson cost.micros), ("beats", toJson cost.beats), ("marks", Json.arr marks), ("said", Json.arr texts.toArray)]

def trial (key : String) (turn : Nat) (sides : String) (limit : Option Nat) (e : Term) : CommandElabM Unit := do
  let sides := sides.splitOn ","
  let k := turn % sides.length
  for s in sides.drop k ++ sides.take k do
    let r ← M146.alone (said s limit e)
    IO.println s!"TRIAL\t{((Json.mkObj [("key", key), ("side", s), ("turn", turn), ("limit", toJson limit)]).mergeObj r).compress}"

end M161

elab "trial " key:str turn:num _how:ident sides:str e:term : command => M161.trial key.getString turn.getNat sides.getString none e
elab "trial_under " limit:num key:str turn:num sides:str e:term : command => M161.trial key.getString turn.getNat sides.getString (some limit.getNat) e
