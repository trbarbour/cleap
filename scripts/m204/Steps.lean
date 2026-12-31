import Cleap.Bridge.M204Bound

/-!
Step M204: how many steps the search for a bound takes, against the number that is proved to suffice. Not a proof, and no input is held out: the theorem covers them all.

    lake env lean --run scripts/m204/Steps.lean

For 1 to 6 unknowns and 1 to 10 rows, 2,000 lists of rows each, with coefficients from -5 to 5, from a fixed seed. In every second list each constant is 0, so that many steps change no number. In the others it is from -12 to 12.
Each search starts where `Tab.settle` ends, once for every unknown. One line for each size: the unknowns, the rows, the searches from a corner, how many had no bound, the most steps with constants of 0 and with others, how many had a step
with the constant 0, and the number of choices of columns, which is more than any search can take.
-/

open Cleap.Bridge.M25Box (Row)
open Cleap.Bridge.M30Bound (Tab start)
open Cleap.Bridge.M187Enough (opening)
open Cleap.Bridge.M204Bound (choose grows stops)

/-- The next number of the generator of Lehmer, and one from `-size` to `size`. -/
def draw (size : Nat) (s : Nat) : Int × Nat := let s := s * 48271 % 2147483647; ((s / 64 % (2 * size + 1) : Nat) - (size : Int), s)

def drawRow (n : Nat) (zero : Bool) (s : Nat) : Row × Nat :=
  let (cs, s) := (List.range n).foldl (init := (([] : List Int), s)) fun (cs, s) _ => let (c, s) := draw 5 s; (c :: cs, s)
  let (k, s) := draw 12 s; ((cs, if zero then 0 else k), s)

/-- Whether one of the steps has the constant 0. -/
def still (j : Nat) : Nat → Tab → Bool
  | 0, _ => false
  | k + 1, t => match grows j t with
    | none => false
    | some q => match stops t q with
      | none => false
      | some p => p.const == 0 || still j k (t.pivot p q)

def main : IO Unit := do
  let budget := 1000000
  let mut seed := 204
  IO.println "unknowns | rows | searches | without a bound | most steps, constants 0 | others | with a step that changes nothing | choices of columns"
  for n in [1, 2, 3, 4, 5, 6] do
    for m in [1, 2, 4, 6, 8, 10] do
      let mut (searches, unbounded, zeros, others, stills) := (0, 0, 0, 0, 0)
      for i in List.range 2000 do
        let zero := i % 2 == 0
        let mut rows : List Row := []
        for _ in List.range m do
          let (r, s) := drawRow n zero seed
          rows := r :: rows; seed := s
        if let (.reached t, _) := (start n (opening rows).facts).settle budget then
          for j in List.range n do
            searches := searches + 1
            let (best, left) := t.bound j budget
            match best with
            | .spent => throw (IO.userError "stopped by the limit")
            | .unbounded _ => unbounded := unbounded + 1
            | .bounded .. => pure ()
            let steps := budget - left
            unless steps < choose (n + m) n do throw (IO.userError "more steps than proved")
            if zero then zeros := max zeros steps else others := max others steps
            if still j steps t then stills := stills + 1
      IO.println s!"{n} | {m} | {searches} | {unbounded} | {zeros} | {others} | {stills} | {choose (n + m) n}"
