import Cleap.Bridge.M180Client
import Cleap.Bridge.M189Retry

/-!
# One request, and how each input has to change by each finder (step M189)

`m189 KEY "SIDES" e` prints a line of JSON for each input and side. Each runs on a thread of its own, with the command's options and limits: the plain reply first, and then the line about the input, as `#logic_neg_find (changing := x)` does. The sides:
`command` is `M180Seek.change`, and `plain`, `retry` and `whole` are the finders of `M189Retry`. Where the plain reply isn't "no result", one line says so.
-/

open Lean Meta Elab Command

namespace M189

open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.M189Retry

/-- `x` on a new thread, which has a count of its own. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  match ← IO.wait (← IO.asTask (((x ctx).run' s).toIO fun _ => .userError "an error outside the command") (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def way (c : M180Seek.Changed) (more : Bool) : Json :=
  let (w, cost) := if more then (c.more, c.cost.1) else (c.less, c.cost.2)
  let nat (x : Option Nat) : Json := x.elim .null toJson
  let said (kind : String) (n least by_ : Option Nat) (stops : List (Nat × Why)) : Json := Json.mkObj [("kind", kind), ("n", nat n), ("least", nat least), ("way", nat by_), ("open_", toJson (stops.map (·.1))),
    ("searches", toJson (cost.map (·.1))), ("searchUs", toJson (cost.map (·.2)))]
  match w with
  | .answer (.exactly n w) ss => said "exactly" n none w ss
  | .answer (.enough n w l) ss => said "enough" n l w ss
  | .answer (.atLeast l) ss => said "atLeast" none l none ss
  | .answer .never ss => said "never" none none none ss
  | .undecided ss => said "undecided" none none none ss
  | .lost w => said s!"lost: {w.text}" none none none []

/-- What the plain reply is, the line, and its cost without the plain reply. -/
def line (side : String) (i : Nat) (e : Term) : CommandElabM Json := do
  let change : NegShow.Asked → MetaM (Option M180Seek.Changed) ← match side with
    | "command" => pure (M180Seek.change · i commandLimits)
    | "plain" => pure (change plain · i commandLimits)
    | "retry" => pure (change retry · i commandLimits)
    | "whole" => pure (change whole · i commandLimits)
    | _ => throwError "no side {side}"
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    liftTermElabM do
      let a ← NegShow.ask e findCmd
      let r ← respond a
      let .done (.choice (.no _)) := r | return Json.mkObj [("said", match r with | .done (.choice (.yes ..)) => "yes" | .done (.table ..) => "table" | _ => "other")]
      let some names ← Change.inputNames a | throwError "no names"
      let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      let c ← change a
      let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      let some c := c | throwError "not read"
      let some name := names[i]? | throwError "no input {i}"
      return Json.mkObj [("said", "no"), ("name", toString name), ("today", c.today), ("up", way c true), ("less", way c false), ("line", c.text (toString name)), ("us", toJson ((t1 - t0) / 1000)), ("beats", toJson (h1 - h0))]

end M189

open M189 in
/-- `n` is the number of inputs. -/
elab "m189 " key:str n:num sides:str e:term : command => do
  for i in List.range n.getNat do
    for side in sides.getString.splitOn "," do
      let r ← alone (line side i e)
      IO.println s!"M189\t{((Json.mkObj [("key", key.getString), ("input", toJson i), ("side", side)]).mergeObj r).compress}"
