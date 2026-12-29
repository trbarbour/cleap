import Common
import Cleap.Bridge.M175Order

/-!
# The finder alone, with six settings (step M175)

    orders FILE

One line for a request: its name, and for each setting the reply, the simplex steps, the microseconds and the thousands of heartbeats. The program stops where two replies contradict, or where a reply is
against `M175Order.after_keeps`.

* `now`: the command's limits, with 128 bits for the sums of the rounds. * `all`: 1,024 bits. * `easy`: as `now`, with easy facts first. * `both`: as `all`, with easy facts first.
* `again`: `now`, and `all` only without an answer. * `after`: `now`, and `both` only without an answer.
-/

open Cleap.Bridge
open M155

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- The reply, and the simplex steps of both halves. -/
def told {n : Nat} {gs : List LeastPoint.Con} (x : M92Joint.Result n gs Unit Unit) : Char × Nat :=
  (replied x.found, last.pivots - (x.second.elim x.first.ending.pivots (·.ending.pivots)))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "orders FILE")
  let ord := M175Order.firstOf (M175Order.easy 128 1000)
  for r in ← requests file do
    let gs := r.guards
    let asked (f : Unit → Char × Nat) : IO (Char × String) := do
      let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      let (c, steps) ← force f
      let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      return (c, s!"{c}\t{steps}\t{(t1 - t0) / 1000}\t{(h1 - h0) / 1000}")
    let now ← asked fun _ => told (M113Look.run r.n gs last)
    let every ← asked fun _ => told (M113Look.run r.n gs all)
    let easy ← asked fun _ => told (M175Order.runBy ord r.n gs last)
    let both ← asked fun _ => told (M175Order.runBy ord r.n gs all)
    let two (x y : M92Joint.Result r.n gs Unit Unit) : Char × Nat := ((told y).1, (told x).2 + (told y).2)
    let again ← asked fun _ =>
      let x := M113Look.run r.n gs last
      if x.found.answers then told x else two x (M113Look.run r.n gs all)
    let after ← asked fun _ =>
      let x := M175Order.after r.n gs last ord 1024
      match x.more with
      | none => told x.usual
      | some y => two x.usual y
    let row := [now, every, easy, both, again, after]
    if ((row.map (·.1)).filter (· != '-')).eraseDups.length > 1 then throw (.userError s!"{r.name}: a contradiction")
    if after.1 != (if now.1 != '-' then now.1 else both.1) then throw (.userError s!"{r.name}: against the theorem")
    IO.println s!"{r.name}\t{"\t".intercalate (row.map (·.2))}"
