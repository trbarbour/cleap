import Common
import Cleap.Bridge.M175Order

/-!
# What step M175's condition says of a request (step M175)

    reach FILE

One line for a request: its name, how many guards have a division by their own common divisor that makes the guards contradict one another, and for each setting of `orders` without a second search what
the condition says of those divisions in the first round of the first half. `+`: one is reserved, so the next round ends the half (`M175Round.next_ends`). `.`: the round ended before its divisions. Otherwise the first budget
that isn't enough for the division that comes furthest: `bits`, `trials` or `places`.
-/

open Cleap.Bridge
open M155
open Cleap.Bridge.M175Order (guards firstOf easy Order)
open Cleap.Bridge.M175Round (arrive lack divided Lack)

def content (r : M23Round.Row) : Nat := r.1.foldl (fun g c => Nat.gcd g c.natAbs) 0

/-- Whether the guards and one more row contradict one another, by the simplex method. -/
def shows (n : Nat) (gs : List LeastPoint.Con) (r : M23Round.Row) : Bool := match (M30Bound.start n (guards gs ++ [(.line 0, r)])).settle 2000 with
  | (.clash _ _, _) => true
  | _ => false

def rank : Lack → Nat × String
  | .nothing => (0, "nothing") | .bits => (1, "bits") | .trials => (2, "trials") | .places => (3, "places")

/-- The best that the condition says of the divisions `ds`. -/
def best (ls : List (Option Lack)) : String :=
  if ls.any (·.isNone) then "+" else ((ls.filterMap id).map rank |>.foldl (fun a b => if a.1 < b.1 then b else a) (0, "nothing")).2

def said (n : Nat) (gs : List LeastPoint.Con) (lim : M92Joint.Limits) (ord : Order) : String :=
  let E := M83Sums.firstHalf n gs lim.facts lim.early
  match arrive E n gs lim.caps.inner .none (lim.rounds - 1) lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, (), ()⟩ with
  | .error _ => "."
  | .ok (_, b) =>
    let fs := ord (guards gs)
    best ((List.range fs.length).filterMap fun i =>
      let p := (i, content (fs[i]?.elim ([], 0) (·.2)))
      if 1 < p.2 && shows n gs (divided fs p) then some (lack lim.caps.rounds lim.divisors (lim.facts - b.held.st.facts.length) b.held.st.facts fs p) else none)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "reach FILE")
  for r in ← requests file do
    let gs := r.guards
    let count := ((guards gs).filter fun x => 1 < content x.2 && shows r.n gs (M23Round.divide (content x.2) x.2)).length
    IO.println s!"{r.name}\t{count}\t{"\t".intercalate ([(last, id), (all, id), (last, firstOf (easy 128 1000)), (all, firstOf (easy 128 1000))].map fun (lim, ord) => said r.n gs lim ord)}"
