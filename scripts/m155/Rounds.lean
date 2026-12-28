import Common

/-!
# The finder's rounds, today and with long sums (step M155)

    rounds FILE

For each request and each half of the search: how it ends with `now` and with `all`, the numbers of facts at the start of each round, the divisors left there, the refused sums, and the first round that starts with other facts or fewer divisors. Where today's half ends in a contradiction: of the facts that it uses, how many follow from single
facts that the long sums have in their last round.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Row Src)
open Cleap.Bridge.M83Sums (Engine firstHalf secondHalf)
open Cleap.Bridge.M92Joint
open M155

/-- What a round starts with. -/
structure Start where
  facts : List (Src × Row)
  pivots : Nat
  divisors : Nat

def Start.rows (s : Start) : List Row := s.facts.map (·.2)

variable {σ : Type}

/-- The starts of the rounds: the same function, asked for one round at a time. -/
def starts (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) : (k pivots divisors : Nat) → Kept σ Unit Unit → List Start
  | 0, _, _, _ => []
  | k + 1, p, d, a =>
    let x := rounds E n gs c .none 1 p d none a
    ⟨E.facts a.held.st, p, d⟩ :: if x.rounds = 0 then starts E n gs c k x.pivots x.divisors x.last else []

def ended {n : Nat} {gs : List Con} (x : End n gs σ Unit Unit) (answers : Bool) : String :=
  let how := match x.way with
    | .table _ => "a long table" | .met .archive => "archive" | .met (.clash _) => "contradiction" | .met (.reply (.point ..)) => "point" | .met (.reply (.excluded ..)) => "excluded"
    | .met (.reply (.stopped .closed)) => "nothing new" | .met (.reply (.stopped .facts)) => "no place" | .met (.reply (.stopped .rounds)) => "rounds" | .met (.reply (.stopped .pivots)) => "steps" | .met (.reply (.stopped _)) => "refused"
  if answers then s!"ANSWER by {how}" else how

/-- One half, from the same state and with the steps and divisors that each side has. -/
def half (name : String) (E : Engine σ) (n : Nat) (gs : List Con) (st : σ) (a b : Nat × Nat) : List String × (Nat × Nat) × (Nat × Nat) :=
  let st : Kept σ Unit Unit := ⟨{ st }, (), ()⟩
  let (x, y) := (rounds E n gs now.caps.inner .none now.rounds a.1 a.2 none st, rounds E n gs all.caps.inner .none all.rounds b.1 b.2 none st)
  let (sx, sy) := (starts E n gs now.caps.inner now.rounds a.1 a.2 st, starts E n gs all.caps.inner all.rounds b.1 b.2 st)
  let side (word : String) (e : String) (s : List Start) (refused : Nat) := s!"    {word}: {e}; facts {s.map (·.facts.length)}, divisors left {s.map (·.divisors)}, refused sums {refused}"
  let first := match (sx.zip sy).findIdx? fun (s, t) => s.rows != t.rows || s.divisors != t.divisors with
    | some i => s!"round {i + 1}{if (sx[i]?.map Start.rows) != (sy[i]?.map Start.rows) then "" else ", in the divisors only"}"
    | none => if sx.length = sy.length then "none" else s!"round {min sx.length sy.length + 1}, which one side doesn't have"
  let used := match x.way with
    | .met (.clash ps) =>
      let rows : List (Src × Row) := (sx.getLast?.elim [] Start.facts).filter fun f => ps.any (·.2 == f.1)
      let there : List Row := sy.getLast?.elim [] Start.rows
      s!"; of {rows.length} facts of today's contradiction {(rows.filter fun (f : Src × Row) => there.any (M30Bound.implied f.2 ·)).length} follow there"
    | _ => ""
  ([s!"  {name}: first other start: {first}{used}", side "now" (ended x (x.told E now.caps).answers) sx x.last.held.refused, side "all" (ended y (y.told E all.caps).answers) sy y.last.held.refused],
    (x.pivots, x.divisors), (y.pivots, y.divisors))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "rounds FILE")
  for r in ← requests file do
    let (n, gs) := (r.n, r.guards)
    let answer (lim : Limits) := replied (M113Look.run n gs lim).found
    IO.println s!"{r.name}: now {answer now}, all {answer all}"
    let (text, a, b) := half "first half" (firstHalf n gs now.facts now.early) n gs (M46Allow.initial gs) (now.pivots, now.divisors) (all.pivots, all.divisors)
    text.forM IO.println
    if !(M113Look.run n gs now).second.isNone || !(M113Look.run n gs all).second.isNone then
      (half "second half" (secondHalf n gs now.toLimits now.early) n gs (M51Retire.initial gs) a b).1.forM IO.println
