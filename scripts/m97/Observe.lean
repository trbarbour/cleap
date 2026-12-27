import Cleap.Bridge.M97Rounds

/-!
Step M97: what step M76's meter sees at restarts. `lake env lean --run scripts/m97/Observe.lean`. Fixed seed, nothing is timed.

Two sets of 10,000 random systems with 2 to 4 unknowns and 3 to 6 guards, for step M30's finder with its limits: coefficients up to 9 and constants up to 40, and
coefficients up to 3 and constants up to 9. The meter notes every first table and every operation. The script stops with an error if a first table has a larger number than the tables of the round before, which `next_facts` excludes.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M30Bound (Reply Limits Tab)
open Cleap.Bridge.M76Loop

def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

/-- A number from `-b` to `b`, for small `b`. -/
def draw (s : UInt64) (b : Nat) : Int := ((s >>> 9).toNat % (2 * b + 1) : Nat) - (b : Int)

def largest (t : Tab) : Nat := (Cleap.Bridge.M57Bits.Tab.all t).foldl (fun m z => max m z.natAbs) 0

/-- For each round, oldest first: the largest number of its first table, that of all its tables, and its pivots. -/
def rounds (es : List Event) : List (Nat × Nat × Nat) :=
  es.reverse.foldl (init := []) (fun rs e => match e, rs with
    | .start t, rs => (largest t, largest t, 0) :: rs
    | .op (.pivot t p q), (a, b, k) :: rs => (a, max b (largest (t.pivot p q)), k + 1) :: rs
    | .op _, rs => rs) |>.reverse

def main : IO Unit := do
  let mut s : UInt64 := 97531864209753186
  for (a, c) in [(9, 40), (3, 9)] do
    let mut later := 0
    let mut restarts := 0
    let mut longer := 0
    let mut above := 0
    let mut same := 0
    let mut idle := 0
    for _ in [0:10000] do
      s := step s
      let n := 2 + (s >>> 7).toNat % 3
      s := step s
      let k := 3 + (s >>> 7).toNat % 4
      let mut gs : List Con := []
      for _ in [0:k] do
        let mut cs : List Int := []
        for _ in [0:n] do s := step s; cs := draw s a :: cs
        s := step s
        gs := ⟨0, cs, draw s c⟩ :: gs
      match find (Meter.all 1000000) [] {} n gs with
      | .error _ => throw <| IO.userError "the limit was reached"
      | .ok (_, es) =>
        let rs := rounds es
        if rs.length > 1 then later := later + 1
        for ((_, top, pivots), (next, _, _)) in rs.zip rs.tail do
          restarts := restarts + 1
          if next > top then throw <| IO.userError "a restart with a larger number"
          if next = top then same := same + 1
          if pivots = 0 then idle := idle + 1
        if rs.tail.any fun r => rs.head?.any (r.1 > ·.1) then longer := longer + 1
        if (rs.zip rs.tail).any fun (x, y) => y.2.1 > x.2.1 then above := above + 1
    IO.println s!"coefficients up to {a}, constants up to {c}: {later} of 10000 requests have a second round, {restarts} restarts"
    IO.println s!"  {longer} requests: a later first table has a larger number than the first one"
    IO.println s!"  {above} requests: a later round's tables have a larger number than those of the round before"
    IO.println s!"  0 restarts: the new first table has a larger number than the round before. {same}: the same largest number"
    IO.println s!"  {idle} restarts after a round without a pivot"
