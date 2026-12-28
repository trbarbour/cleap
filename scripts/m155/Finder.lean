import Common

/-!
# The finder alone, with four settings (step M155)

    finder FILE

One line for a request: its name, whether today's search refused no sum of the rounds (`c`), and for `now`, `last`, `all` and `again` the reply, the simplex steps, the microseconds and the thousands of heartbeats. The program stops where a reply is against `M155Again.again_answers` or `last_keeps`, or two contradict.
-/

open Cleap.Bridge
open M155

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- The reply, and the simplex steps of both halves. -/
def told {n : Nat} {gs : List LeastPoint.Con} (lim : M92Joint.Limits) (x : M92Joint.Result n gs Unit Unit) : Char × Nat :=
  (replied x.found, lim.pivots - (x.second.elim x.first.ending.pivots (·.ending.pivots)))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "finder FILE")
  for r in ← requests file do
    let gs := r.guards
    let asked (f : Unit → Char × Nat) : IO (Char × String) := do
      let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      let (c, steps) ← force f
      let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
      return (c, s!"{c}\t{steps}\t{(t1 - t0) / 1000}\t{(h1 - h0) / 1000}")
    let one (lim : M92Joint.Limits) := asked fun _ => told lim (M113Look.run r.n gs lim)
    let (a, b, c) := (← one now, ← one last, ← one all)
    let d ← asked fun _ =>
      let x := M155Again.again r.n gs last 1024
      let (_, s) := told last x.short
      match x.long with
      | none => told last x.short
      | some y => let (c, t) := told all y; (c, s + t)
    let answers := [a.1, b.1, c.1, d.1].filter (· != '-')
    if answers.eraseDups.length > 1 then throw (.userError s!"{r.name}: a contradiction")
    if (a.1 != '-' && b.1 == '-') || (d.1 != '-') != (b.1 != '-' || c.1 != '-') then throw (.userError s!"{r.name}: against the theorem")
    let clear := M145Equal.clear (M113Look.run r.n gs now)
    IO.println s!"{r.name}\t{if clear then "c" else "u"}\t{a.2}\t{b.2}\t{c.2}\t{d.2}"
