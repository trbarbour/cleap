import Cleap.Bridge.M174Divide
import Named

/-!
# Step M174: the variants as commands, what stops the search, and answers as data

- `#m174_first e`, `#m174_after e`: `#logic_neg_find`, with each row divided by its common divisor before the search, or in a second search after the first one has stopped.
- `m174_trace KEY e`: the rows of the request `e`, every limit that was in the way of the command's search, its answer with a larger allowance for divisors and nothing else changed, and the variants' searches.
- `m174_typed KEY e`: the replies of the command and of the variants, as data with the evidence.
-/

namespace M174

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegFind
open Cleap.Bridge.M174Divide (Way)
open M143 (asCommand line row src)

def run (way : Way) (e : Term) : CommandElabM Unit :=
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do liftTermElabM do (← M174Divide.respond way (← NegShow.ask e findCmd)).say findCmd

elab "#m174_first " e:term : command => run .first e
elab "#m174_after " e:term : command => run .after e

def found : Found → String
  | .no _ => "no"
  | .yes _ => "yes"
  | .stopped _ => "open"

/-- The allowances that are tried in place of 1,000. -/
def allowances : List Nat := [1000, 2000, 3000, 4000, 8000, 16000]

/-- For divisors: why no more were tried, the first one left out, and its row or line. The rest is in the command's words. -/
def barrier : M135Miss.Barrier → String
  | .divisor l =>
    let why := match l.cause with
      | .exhausted => "the allowance for divisors was used up"
      | .skipped => "no room for another fact"
    s!"{why}, before {l.first.divisor} for {(src l.first.fact).compress}"
  | b => M144Stops.Barrier.text b

/-- A search with its answer, what was in its way, and its time in microseconds. -/
def timed (x : Unit → Found × List M135Miss.Barrier) : MetaM Json := do
  let t ← IO.monoNanosNow
  let r := x ()
  let answer := found r.1
  let barriers := r.2.map barrier
  let t' ← if answer.length + barriers.length = 0 then pure t else IO.monoNanosNow
  return .mkObj [("answer", answer), ("barriers", toJson barriers), ("us", toJson ((t' - t) / 1000))]

elab "m174_trace " key:str e:term : command => asCommand do
  let .ok (p, _) ← problem (← NegShow.ask e) | throwError "no rows: {e}"
  let n := p.names.length
  let lim := commandLimits
  let more ← allowances.mapM fun d => return (toString d, ← timed fun _ => M144Stops.look n p.rows { lim with divisors := d } ())
  line "TRACE" [("key", key.getString), ("names", toJson p.names), ("rows", .arr (p.rows.map row).toArray), ("divisors", .mkObj more), ("tight", .arr ((p.rows.map M174Divide.tight).map row).toArray),
    ("first", ← timed (M174Divide.look .first n p.rows lim)), ("after", ← timed (M174Divide.look .after n p.rows lim))]

elab "m174_typed " key:str e:term : command => asCommand do
  let a ← NegShow.ask e
  line "TYPED" [("key", key.getString), ("find", ← M154.replied (respond a)), ("first", ← M154.replied (M174Divide.respond .first a)), ("after", ← M154.replied (M174Divide.respond .after a))]

end M174
