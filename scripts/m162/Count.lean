import Cleap.Bridge.M162Found

/-!
# Step M162: whole corners that aren't an answer, counted with and without eviction

    lake env lean --run scripts/m162/Count.lean > scripts/m162/recorded.txt

outside the build and CI, about three minutes. Small random guards, with room for one to three facts more than guards. The theorem says that nothing is broken without eviction, so
that part is a check of the program. With eviction it finds the example of `M162Tests.pair`.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)

structure Family where
  unknowns : Nat
  guards : Nat
  /-- The largest coefficient and the largest constant. -/
  coefficient : Nat
  constant : Nat

def families : List Family := [⟨2, 2, 5, 9⟩, ⟨2, 3, 4, 6⟩, ⟨3, 3, 3, 5⟩, ⟨3, 4, 5, 20⟩, ⟨3, 5, 3, 6⟩, ⟨4, 5, 3, 6⟩]

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- The number from `-b` to `b` that a state gives. -/
def within (s b : Nat) : Int := Int.ofNat (s / 2 ^ 33 % (2 * b + 1)) - Int.ofNat b

def guards (f : Family) (seed : Nat) : List Con := Id.run do
  let mut s := next (seed + 77)
  let mut out := []
  for i in List.range f.guards do
    let mut cs := []
    for _ in List.range f.unknowns do
      s := next s
      cs := within s f.coefficient :: cs
    s := next s
    out := ⟨i + 1, cs, within s f.constant⟩ :: out
  return out.reverse

def size (gs : List Con) : Nat := (gs.map fun (g : Con) => g.k.natAbs + (g.cs.map Int.natAbs).sum).sum

/-- The points tried in each half, and those that break a guard. -/
structure Count where
  first : Nat := 0
  later : Nat := 0
  broken : Nat := 0
  smallest : Option (List Con) := none

def main : IO Unit := do
  IO.println "6,000 requests a line: whole corners tried in the first half, in the second, and those that break a guard, with the smallest such request"
  for evict in [false, true] do
    for f in families do
      for room in [1, 2, 3] do
        let mut c : Count := {}
        for seed in List.range 6000 do
          let gs := guards f seed
          let lim : M92Joint.Limits := { facts := f.guards + room, evict, caps := { table := 1024 } }
          let a := M92Joint.firstPart f.unknowns gs lim M162Found.points () []
          let first := a.ending.last.events.length
          let all := M162Found.tried f.unknowns gs lim
          let broken := (all.filter fun y => !gs.all (·.holds y)).length
          c := { c with first := c.first + first, later := c.later + (all.length - first), broken := c.broken + broken }
          if 0 < broken && (c.smallest.all fun old => size gs < size old) then c := { c with smallest := some gs }
        IO.println s!"evict {evict}, {f.unknowns} unknowns, {f.guards} guards, {f.guards + room} places: {c.first}, {c.later}, {c.broken}{(c.smallest.map fun gs => s!"  {gs.map fun g => (g.cs, g.k)}").getD ""}"
