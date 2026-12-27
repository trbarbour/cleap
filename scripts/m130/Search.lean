import Cleap.Bridge.M130Seed

/-!
# The smallest examples of step M130 (doc/TASK-LEAN-AFTER-1017.md, M130)

`search130 UNKNOWNS GUARDS WEIGHT` goes through all systems of so many guards whose numbers add up to at most WEIGHT, signs left out. It gives each of them every seed of one step, and prints
for each kind of change the lightest system. The order of the guards doesn't count as another system.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (implied cuts)
open Cleap.Bridge.M51Retire
open Cleap.Bridge.M130Seed

namespace M130Search

/-- All lists of this many whole numbers with this weight. -/
def vectors : Nat → Nat → List (List Int)
  | 0, w => if w = 0 then [[]] else []
  | n + 1, w => (List.range (w + 1)).flatMap fun a => (vectors n (w - a)).flatMap fun v =>
      if a = 0 then [0 :: v] else [(a : Int) :: v, (-(a : Int)) :: v]

/-- The guards up to a weight, the lightest first, each with its weight. A guard without an unknown is left out. -/
def guards (n most : Nat) : Array (Nat × Con) := ((List.range (most + 1)).flatMap fun w => (vectors (n + 1) w).filterMap fun v =>
  if v.dropLast.any (· != 0) then some (w, ⟨0, v.dropLast, v.getLastD 0⟩) else none).toArray

/-- Everything that follows in one step: a division with rounding of one guard, or a sum of two sources, divided by the common divisor. -/
def steps (n : Nat) (gs : List Con) : List (List (Int × Src) × (Row → Nat)) :=
  let sources := (List.range gs.length).map Src.row ++ (List.range n).map Src.unknown
  (cuts ((initial gs).facts.map Fact.pair)).map (fun (ps, d) => (ps, fun (_ : Row) => d)) ++
    (sources.zipIdx.flatMap fun (s, i) => (sources.drop (i + 1)).map fun t => ([((1 : Int), s), (1, t)], M41Pair.common))

def seeds (n : Nat) (gs : List Con) : List (Seed n gs) := (steps n gs).filterMap fun (ps, d) =>
  (propose n gs [] ps d).bind fun (lines, src, _) => (Seed.make n gs lines src).toOption

def verdict {n : Nat} {gs : List Con} : Found n gs → String
  | .replied (.excluded ..) => "excluded"
  | .replied (.point ..) => "point"
  | _ => "stopped"

structure Example where
  weight : Nat
  text : String

def settings : List (String × Bool × Bool) := [("both ways to retire", true, true), ("dominance only", true, false), ("neither", false, false)]

partial def systems (rows : Array (Nat × Con)) (use : Nat → List Con → IO Unit) : Nat → Nat → Nat → List Con → Nat → IO Unit
  | 0, _, _, acc, w => use w acc.reverse
  | m + 1, from_, left, acc, w => do
    let mut i := from_
    while h : i < rows.size do
      let (v, c) := rows[i]
      if v > left then break
      systems rows use m i (left - v) (c :: acc) (w + v)
      i := i + 1

/-- What a change is put down to, as in `PROTOCOL.md`: does it come with a slot less and no seed, and does it stay with the seed and a slot more? -/
def cause (slot seed : Bool) : String := match slot, seed with
  | true, true => " by either"
  | true, false => " by the slot"
  | false, true => " by the seed"
  | false, false => " by both together"

def main (args : List String) : IO Unit := do
  let [some n, some m, some most] := args.map (·.toNat?) | throw (.userError "search130 UNKNOWNS GUARDS WEIGHT")
  let best ← IO.mkRef (#[] : Array (String × Example))
  let pairs ← IO.mkRef 0
  let all ← IO.mkRef 0
  systems (guards n most) (fun w gs => do
    all.modify (· + 1)
    let ss := seeds n gs
    for (name, dominance, evict) in settings do
      for extra in [1, 2, 3] do
        let lim : Limits := { facts := m + extra, dominance, evict }
        let go := fun (lim : Limits) st => (rounds lim n gs lim.rounds lim.pivots st).found
        let a := go lim (initial gs)
        for s in ss do
          pairs.modify (· + 1)
          let b := go lim (seeded s)
          let c := compare a b
          if c == .lost || c == .gained then
            let slot := answered (go { lim with facts := lim.facts - 1 } (initial gs)) != answered a
            let seed := answered (go { lim with facts := lim.facts + 1 } (seeded s)) != answered a
            let known := gs.any fun c => implied s.row (c.cs, c.k)
            let key := s!"{name}, {extra} slots, {verdict a} to {verdict b}{cause slot seed}{if known then ", seed implied" else ""}"
            let old := (← best.get).findIdx? (·.1 == key)
            let new : Example := ⟨w, s!"{gs.map fun c => (c.cs, c.k)} seed {s.row}"⟩
            match old with
            | none => best.modify (·.push (key, new))
            | some i => best.modify (·.modify i fun (k, e) => (k, if w < e.weight then new else e))) m 0 most [] 0
  IO.println s!"{n} unknowns, {m} guards, weight at most {most}: {← all.get} systems, {← pairs.get} pairs"
  for (key, e) in (← best.get).qsort (·.1 < ·.1) do IO.println s!"  {key}: weight {e.weight}, {e.text}"

end M130Search

def main := M130Search.main
