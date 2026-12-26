import Cleap.Bridge.M21Client
import Cleap.Bridge.M53Mixed

/-!
# The measurement of step M53 (doc/TASK-LEAN-AFTER-654.md, M53)

`m53 FILE LIMIT SIDE` takes all unknowns of each request of FILE but the first out, in every order, on the rows that Lean builds from the original term. LIMIT
is the driver's limit on rows. A line of FILE is a name, the number of unknowns and the guards. A line of the output has these fields:

  the name; the order; the end (`complete`, `residual`, `wide:NEEDED`); the original places that are out; the magnitudes and the numbers of rows of the links;
  what is left, `r` for a row and `p` for a condition on the remainder, and before them the magnitude at a residual end;
  for each point of the unknowns that are left, with numbers below SIDE, the original point with the hidden numbers put back, or `-`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M53Mixed

namespace M53Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

/-- Every order of the list, in the order of the dictionary. -/
def orders : (fuel : Nat) → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | fuel + 1, xs => xs.flatMap fun x => (orders fuel (xs.erase x)).map (x :: ·)

/-- The points with numbers below the side, the first number slowest. -/
def points (side : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range side).flatMap fun x => (points side n).map (x :: ·)

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showNeed : Need → String
  | .row r => s!"r{showRow r}"
  | .parity l u => s!"p{showRow l}|{showRow u}"

def showEnd {m : Nat} {rows : List Row} : End m rows → List String
  | .complete => ["complete", ";".intercalate (rows.map fun r => showNeed (.row r))]
  | .residual _ _ l _ _ => ["residual", ";".intercalate (toString l.magnitude :: l.needs.map showNeed)]
  | .wide _ needed => [s!"wide:{needed}", ";".intercalate (rows.map fun r => showNeed (.row r))]
  | .absent _ => ["absent", ""]

def run (limit side : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for order in orders n ((List.range n).drop 1) do
    let o := Cleap.Bridge.M53Mixed.run limit n order rows
    let [kind, left] := showEnd o.fin | throw (.userError r.name)
    let found := (points side o.size).map fun y => if o.Holds y then commas (o.lift y) else "-"
    IO.println ("\t".intercalate
      [r.name, commas order, kind, commas o.taken, commas o.chain.magnitudes, commas o.chain.counts, left, ";".intercalate found])

end M53Measure

def main (args : List String) : IO Unit := do
  let [file, limit, side] := args | throw (.userError "m53 FILE LIMIT SIDE")
  let limit ← IO.ofExcept (M53Measure.number limit)
  let side ← IO.ofExcept (M53Measure.number side)
  for s in ← IO.FS.lines file do M53Measure.run limit side (← IO.ofExcept (M53Measure.readRequest s))
