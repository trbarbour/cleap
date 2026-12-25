import Cleap.Bridge.M21Client
import Cleap.Bridge.M44Scale

/-!
# The measurement of step M44 (doc/TASK-LEAN-AFTER-625.md, M44)

`m44 FILE SIDE` takes each unknown but the first out of each request of FILE, on the rows that Lean builds from the original term. A line of FILE is a name,
the number of unknowns and the guards. A line of the output: the name, the place, the magnitude, the needs, `r` for a row and `p` for a pair with a condition
on the remainder; then for each point of the others with numbers below SIDE the hidden number, or `-`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale

namespace M44Measure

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

/-- The points with numbers below the side, the first number slowest. -/
def points (side : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range side).flatMap fun x => (points side n).map (x :: ·)

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showNeed : Need → String
  | .row r => s!"r{showRow r}"
  | .parity l u => s!"p{showRow l}|{showRow u}"

def run (side : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for i in (List.range n).drop 1 do
    let .ok l := takeOutAny n i rows | throw (.userError s!"{r.name}: refused at {i}")
    let hidden := (points side (n - 1)).map fun y => if l.Holds y then toString (l.witness y) else "-"
    IO.println ("\t".intercalate [r.name, toString i, toString l.magnitude, ";".intercalate (l.needs.map showNeed), commas hidden])

end M44Measure

def main (args : List String) : IO Unit := do
  let [file, side] := args | throw (.userError "m44 FILE SIDE")
  let side ← IO.ofExcept (M44Measure.number side)
  for s in ← IO.FS.lines file do M44Measure.run side (← IO.ofExcept (M44Measure.readRequest s))
