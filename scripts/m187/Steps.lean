import Cleap.Bridge.M187Enough

/-!
Step M187: how many steps the search of `oneSum` takes, against the limit that is proved to suffice. Not a proof, and no input is held out: the theorem covers them all.

    lake env lean --run scripts/m187/Steps.lean

For 1 to 6 unknowns and 1 to 10 rows, 2,000 lists of rows each, with coefficients from -5 to 5 and constants from -12 to 12, from a fixed seed. One line for each size: the unknowns, the rows, how many lists have a
contradiction in fractions, the most steps with one and without, and the limit `2 ^ (unknowns + rows) - 1`.
-/

open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M30Bound (start)
open Cleap.Bridge.M187Enough (opening)

/-- The next number of the generator of Lehmer, and one from `-size` to `size`. -/
def draw (size : Nat) (s : Nat) : Int × Nat := let s := s * 48271 % 2147483647; ((s / 64 % (2 * size + 1) : Nat) - (size : Int), s)

def drawRow (n : Nat) (s : Nat) : Row × Nat :=
  let (cs, s) := (List.range n).foldl (init := (([] : List Int), s)) fun (cs, s) _ => let (c, s) := draw 5 s; (c :: cs, s)
  let (k, s) := draw 12 s; ((cs, k), s)

def main : IO Unit := do
  let budget := 1000000
  let mut seed := 187
  IO.println "unknowns | rows | contradictions of 2,000 | most steps with one | without | limit that suffices"
  for n in [1, 2, 3, 4, 5, 6] do
    for m in [1, 2, 4, 6, 8, 10] do
      let mut found := 0
      let mut most := 0
      let mut others := 0
      for _ in List.range 2000 do
        let mut rows : List Row := []
        for _ in List.range m do
          let (r, s) := drawRow n seed
          rows := r :: rows; seed := s
        match (start n (opening rows).facts).settle budget with
        | (.clash _ _, left) => found := found + 1; most := max most (budget - left)
        | (.reached _, left) => others := max others (budget - left)
        | (.spent, _) => throw (IO.userError "stopped by the limit")
      IO.println s!"{n} | {m} | {found} | {most} | {others} | {2 ^ (n + m) - 1}"
