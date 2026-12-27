import Cleap.Bridge.M46Allow
import Cleap.Bridge.M56Scale

/-! Step M118: points kept and lost by dividing the guards. `PROTOCOL.md` says what is counted. -/

open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M46Allow (Limits Found find)
open Cleap.Bridge.M56Scale (scaled divides common)

namespace M118Count

/-- Number `i` of the stream of a seed. -/
def draw (seed i : Nat) : Nat :=
  ((((seed * 6364136223846793005 + i * 1442695040888963407 + 1013904223) % 2 ^ 64) / 2 ^ 32) * 2654435761 % 2 ^ 64) / 2 ^ 16

structure System where
  unknowns : Nat
  rows : List Con

/-- `exact`: the constant is a multiple of the factor. -/
def system (exact : Bool) (seed : Nat) : System :=
  let n := 2 + draw seed 1 % 2
  let rows := (List.range (2 + draw seed 2 % 3)).map fun r =>
    let factor : Int := 1 + draw seed (100 * r + 3) % 5
    let k : Int := (draw seed (100 * r + 50) % 31 : Nat) - 15
    ⟨r + 1, (List.range n).map fun j => factor * ((draw seed (100 * r + 10 + j) % 9 : Nat) - 4 : Int), if exact then factor * k else k⟩
  ⟨n, rows⟩

/-- Each common divisor divides its constant. -/
def System.whole (s : System) : Bool := s.rows.all fun c => common c.cs ≤ 1 || c.k % (common c.cs : Int) == 0

inductive Outcome where
  | excluded | point (y : List Nat) | stopped
  deriving BEq

def run (rounds n : Nat) (gs : List Con) : Outcome := match (find { rounds, divisors := 100000 } n gs).1 with
  | .replied (.excluded ..) => .excluded
  | .replied (.point y ..) => .point y
  | .replied (.stopped _) | .short .. => .stopped

structure Tally where
  requests : Nat := 0
  same : Nat := 0
  other : Nat := 0
  lost : Nat := 0
  gained : Nat := 0
  deriving Repr

/-- The second outcome against the first. -/
def Tally.add (t : Tally) : Outcome → Outcome → Except String Tally
  | .point _, .excluded | .excluded, .point _ => .error "an exclusion stands against a point"
  | .point y, .point z => .ok (if y == z then { t with requests := t.requests + 1, same := t.same + 1 } else { t with requests := t.requests + 1, other := t.other + 1 })
  | .point _, .stopped => .ok { t with requests := t.requests + 1, lost := t.lost + 1 }
  | .stopped, .point _ => .ok { t with requests := t.requests + 1, gained := t.gained + 1 }
  | _, _ => .ok { t with requests := t.requests + 1 }

/-- The divided guards, with those that were divided at the end. -/
def late (n : Nat) (gs : List Con) : List Con := scaled n (gs.filter (!divides n ·) ++ gs.filter (divides n ·))

structure Result where
  full : Tally := {}
  one : Tally := {}
  late : Tally := {}
  /-- Of the points lost with 8 rounds, those that `late` has. -/
  recovered : Nat := 0
  deriving Repr

def count (exact : Bool) (first number : Nat) : Except String Result :=
  (List.range number).foldlM (init := {}) fun r i => do
    let s := system exact (first + i)
    if exact && !s.whole then return r
    let n := s.unknowns
    let base := run 8 n s.rows
    let divided := run 8 n (scaled n s.rows)
    let last := run 8 n (late n s.rows)
    let recovered := match base, divided, last with
      | .point _, .stopped, .point _ => r.recovered + 1
      | _, _, _ => r.recovered
    return ⟨← r.full.add base divided, ← r.one.add (run 1 n s.rows) (run 1 n (scaled n s.rows)), ← r.late.add base last, recovered⟩

def show' (name : String) : Except String Result → IO Unit
  | .error e => throw (IO.userError s!"{name}: {e}")
  | .ok r => do
    let line := fun (what : String) (t : Tally) => IO.println s!"{name} {what}: requests {t.requests}, same point {t.same}, another point {t.other}, lost {t.lost}, gained {t.gained}"
    line "8 rounds" r.full; line "1 round" r.one; line "8 rounds, divided last" r.late
    IO.println s!"{name}: {r.recovered} of the {r.full.lost} lost points are there with the divided guards last"

#eval show' "exact" (count true 1000000 20000)
#eval show' "any" (count false 1000000 20000)

end M118Count
