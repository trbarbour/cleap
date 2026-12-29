import Common
import Cleap.Bridge.M182Retry
import Cleap.Bridge.M182Second

/-!
# The search alone, with five settings (step M182)

    orders FILE

One line for a request: its name, and for each setting the reply with what stopped it, the microseconds and the thousands of heartbeats. The program stops where two replies contradict, or where a reply is against `M182Retry.look_keeps`.

* `written`: the search before step M170A, on the guards as they were written. * `now`: the command's, which divides each guard by its common divisor first.
* `easy`: as `now`, with easy facts first. * `once`: as `now`, with divisions in the first round only. * `retry`: `now`, and after a missed division the small second search.
-/

open Cleap.Bridge
open M155

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def stops (bs : List M135Miss.Barrier) : String :=
  "".intercalate (bs.map fun
    | .divisor _ => "d" | .rounds => "r" | .steps => "p" | .facts => "f" | .archive => "a" | .table _ => "t" | .sum _ => "s" | .final _ => "l" | .replay _ => "c" | .error _ => "e").eraseDups

def told {n : Nat} {gs : List LeastPoint.Con} (r : M92Joint.Result n gs Unit Unit) : String := s!"{replied r.found}{stops r.barriers}"

/-- A setting's reply, with its costs. The first character is `y`, `n` or `-`. -/
def asked (f : Unit → String) : IO String := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let s ← force f
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  return s!"{s}\t{(t1 - t0) / 1000}\t{(h1 - h0) / 1000}"

def retried (r : NegFind.Found × List M135Miss.Barrier) : String :=
  match r.1 with
  | .yes .. => "y"
  | .no .. => "n"
  | .stopped .. => s!"-{stops r.2}"

def settings (r : Request) : List (Unit → String) :=
  let gs := r.guards
  let ds := gs.map M174Divide.tight
  [fun _ => told (M113Look.run r.n gs last), fun _ => told (M113Look.run r.n ds last), fun _ => told (M175Order.runBy M182Retry.order r.n ds last),
    fun _ => told (M175Order.runBy M182Second.once r.n ds last), fun _ => retried (M182Retry.look r.n gs last ())]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "orders FILE")
  for r in ← requests file do
    let row ← (settings r).mapM asked
    let heads := row.map (·.front)
    if (heads.filter (· != '-')).eraseDups.length > 1 then throw (.userError s!"{r.name}: a contradiction")
    let [_, now, _, _, retry] := heads | throw (.userError r.name)
    if now != '-' && retry != now then throw (.userError s!"{r.name}: against the theorem")
    IO.println s!"{r.name}\t{"\t".intercalate row}"
