import Names
import Cleap.Bridge.NegFind
import Cleap.Bridge.M182Retry

/-!
# `#logic_neg_find` with a second search, beside the command (step M182)

`trial KEY TURN HOW "SIDES" e` has the form of step M143A's, so that its requests can be asked here. Each side answers for `e`, on a thread of its own, and prints one line of JSON. `TURN` says which side is first. `trial_under LIMIT KEY TURN "SIDES" e` does so with another heartbeat limit.

The sides: `now` is the command's search, `again` the same once more, for the noise, and `retry` is `M182Retry.look`. **All three run the same private copy of the command's body**: `answer` and `respond` are its own, but for the search, which is a
parameter, and `note`, which says whether the first search missed a division. A query with a choice still goes to the command's own search for alternatives.
-/

open Lean Meta Elab Command

namespace M182

open Cleap.Bridge
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind hiding answer respond
open Cleap.Bridge.M144Stops (Watch First Stage within over after)

abbrev Search := (n : Nat) → (gs : List Con) → (lim : M92Joint.Limits) → Unit → Found × List M135Miss.Barrier

/-- **The fast way**, with the stage of each end. -/
def answer (search : Search) (note : Bool → MetaM Unit) (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Reply := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List M135Miss.Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let (p, claim) ← match ← stage .request (problem a) with
    | .ok (.plain p claim) => pure (p, claim)
    | .ok (.choice t k m ws _) => return .choice (← M178Find.search watch (m.elim (M178Find.anyResult t k) (M179Find.oneValue t k)) lim ws).2
    | .error w => ended .request w
  let ((found, barriers), spent) ← stage .search do
    let r := search p.names.length p.rows lim ()
    note (M182Retry.missed r.2)
    return (r, ← over)
  -- What the search used up is noticed only here.
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check (watch .check)
      let some m ← check (read? (Option Nat) p.known.value) | ended .check (.unread "requested value")
      pure (Direct.no p.names p.rows m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do read? (Option Nat) (← mkAppM p.number #[toExpr us, p.known.nums, p.body]) | ended .check (.unread "result")
      pure (Direct.yes p.names us r)
  match ← check do confirms? (← claim found) with
  | none => return .direct found
  | some w => ended .check w

/-- **The reply.** The fast way has one part in `part` of the heartbeat limit, and the rest is kept for the table. -/
def respond (search : Search) (note : Bool → MetaM Unit) (a : Asked) (lim : M92Joint.Limits := commandLimits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM M144Stops.Reply := do
  after watch a (← withShare part (answer search note watch a lim).run)

def searchOf : String → CommandElabM Search
  | "now" | "again" => return M174Divide.look
  | "retry" => return M182Retry.look
  | s => throwError "no side {s}"

/-- The body of `#logic_neg_find`, with a note of when each stage begins. -/
def find (search : Search) (missed : IO.Ref Bool) (marks : IO.Ref (Array (String × Nat))) (e : Term) : CommandElabM Unit :=
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    liftTermElabM do
      let watch : Watch := fun s => do marks.modify (·.push (s!"{repr s}".splitOn "." |>.getLast!, ← IO.monoNanosNow))
      (← respond search (missed.set ·) (← NegShow.ask e findCmd) (watch := watch)).say findCmd

def said (s : String) (limit : Option Nat) (e : Term) : CommandElabM Json := do
  let before ← get
  let marks ← IO.mkRef #[]
  let missed ← IO.mkRef false
  let search ← searchOf s
  modify fun s => { s with messages := {} }
  let start ← IO.monoNanosNow
  let run : CommandElabM Unit := try find search missed marks e catch x => logException x
  let (_, cost) ← M146.timed (match limit with
    | none => run
    | some k => withScope (fun s => { s with opts := maxHeartbeats.set s.opts k }) run)
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  set before
  let marks := (← marks.get).map fun (s, t) => Json.arr #[toJson s, toJson ((t - start) / 1000)]
  return Json.mkObj [("us", toJson cost.micros), ("beats", toJson cost.beats), ("missed", toJson (← missed.get)), ("marks", Json.arr marks), ("said", Json.arr texts.toArray)]

def trial (key : String) (turn : Nat) (sides : String) (limit : Option Nat) (e : Term) : CommandElabM Unit := do
  let sides := sides.splitOn ","
  let k := turn % sides.length
  for s in sides.drop k ++ sides.take k do
    let r ← M146.alone (said s limit e)
    IO.println s!"TRIAL\t{((Json.mkObj [("key", key), ("side", s), ("turn", turn), ("limit", toJson limit)]).mergeObj r).compress}"

end M182

elab "trial " key:str turn:num _how:ident sides:str e:term : command => M182.trial key.getString turn.getNat sides.getString none e
elab "trial_under " limit:num key:str turn:num sides:str e:term : command => M182.trial key.getString turn.getNat sides.getString (some limit.getNat) e
