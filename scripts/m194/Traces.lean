import Common
import Lean.Data.Json
import Cleap.Bridge.M194Stops

/-!
# Both searches with a trace of their own (step M194)

    traces FILE

For each request of `FILE` that the first search doesn't answer, one line of JSON: what `M194Stops.look` says, and both searches run once more with **counters that the search doesn't have**. They count the steps and the divided facts as the search notes them, and keep the longest number of a table. A step that is refused isn't noted, so `wide` is the longest number of a table where 65,536 bits are allowed. For each half there is
also what it has left of its allowances, and the size of its last state. The limits aren't printed: the program that reads this knows them by itself.
-/

open Lean
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M194Stops Cleap.Bridge.M194Words

namespace M194

structure Tables where
  steps : Nat := 0
  /-- The longest number that a table had or that a step made. -/
  bits : Nat := 0

structure Sums where
  /-- Facts that were divided, and noted by the search. -/
  cuts : Nat := 0

def counters : Notes Tables Sums where
  start t s := { s with bits := max s.bits (M57Bits.Tab.size t) }
  op o s := { steps := s.steps + (if o matches .pivot .. then 1 else 0), bits := max s.bits o.need }
  event e s := match e with
    | .sum (.cut _) .. => { s with cuts := s.cuts + 1 }
    | _ => s

def barrier : M135Miss.Barrier → Json
  | .divisor l => toJson [if l.cause matches .exhausted then "divisions" else "skipped"]
  | .rounds => toJson ["rounds"]
  | .steps => toJson ["steps"]
  | .facts => toJson ["facts"]
  | .archive => toJson ["archive"]
  | .table h => Json.arr #["table", toJson (bits? h)]
  | .sum w => Json.arr #["sum", toJson w.bits]
  | .final b => Json.arr #["final", toJson b]
  | .replay b => Json.arr #["replay", toJson b]
  | .error _ => toJson ["error"]

/-- A half: what is left of its allowances, and the size of its last state. -/
def half {n : Nat} {gs : List Con} {σ : Type} (facts lines : σ → Nat) (p : Part n gs σ Tables Sums) : Json :=
  Json.mkObj [("rounds", toJson p.ending.rounds), ("stepsLeft", toJson p.ending.pivots), ("divisionsLeft", toJson p.ending.divisors), ("facts", toJson (facts p.ending.last.held.st)), ("lines", toJson (lines p.ending.last.held.st)),
    ("steps", toJson p.ending.last.tables.steps), ("bits", toJson p.ending.last.tables.bits), ("cuts", toJson p.ending.last.events.cuts), ("barriers", toJson ((M135Miss.barriers p).map barrier))]

def search (ord : M175Order.Order) (n : Nat) (gs : List Con) (lim : Limits) : Json :=
  let r := M175Order.findBy ord n gs lim counters {} {}
  let long := M175Order.findBy ord n gs { lim with caps := { lim.caps with table := 65536 } } counters {} {}
  Json.mkObj [("answers", r.found.answers), ("wide", toJson ((long.second.map (·.ending.last.tables.bits)).getD long.first.ending.last.tables.bits)), ("halves", Json.arr (#[half (·.facts.length) (·.lines.length) r.first] ++ (r.second.map (half (·.facts.length) (·.lines.length))).toArray))]

def told : NegFind.Found → String
  | .yes _ => "yes"
  | .no _ => "no"
  | .stopped _ => "stopped"

def traced (key : String) (n : Nat) (gs : List Con) : IO Unit := do
  let lim := NegFind.commandLimits
  let r := look n gs lim ()
  if (M174Divide.look n gs lim ()).1 matches .yes _ | .no _ then return
  let ended (e : Ended) := toJson (e.barriers.map barrier)
  let says := match r with
    | .ok _ => Json.null
    | .error s => Json.mkObj [("text", s.text), ("first", ended s.first), ("second", match s.second with | .stopped e => ended e | .skipped w => toJson (reprStr w))]
  let first := search id n (gs.map M174Divide.tight) lim
  let second := search M182Retry.order n gs (M182Retry.small lim)
  IO.println s!"{(Json.mkObj [("key", key), ("found", told (found r)), ("says", says), ("first", first), ("second", second)]).compress}"

end M194

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "traces FILE")
  for r in ← M155.requests file do M194.traced r.name r.n r.guards
