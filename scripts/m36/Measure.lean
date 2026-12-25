import Cleap.Bridge.M21Client
import Cleap.Bridge.M36Even

/-!
# The measurement of step M36 (doc/TASK-LEAN-AFTER-588.md, M36)

`m36 FILE SIDE` takes each unknown but the first out of each request of FILE, with the divisors 1, 2 and 3, on the rows that Lean builds from the original
term. A line of FILE is a name, the number of unknowns and the guards. A line of the output: the name, the place, the divisor, the reply, and
  done         the needs, `r` for a row and `p` for a pair with a condition on the remainder; then for each point of the others with numbers below SIDE the
               hidden number, or `-`
  unsupported  the row and the coefficient
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even

namespace M36Measure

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
    for d in [1, 2, 3] do
      let reply := match takeOut d n i rows with
        | .ok p =>
          let qs := needs d p
          let hidden := (points side (n - 1)).map fun y => if AllHold d qs y then toString (witness d p y) else "-"
          ["done", ";".intercalate (qs.map showNeed), commas hidden]
        | .error (.unsupported w) => ["unsupported", toString w.row, toString w.coefficient]
        | .error _ => ["refused"]
      IO.println ("\t".intercalate ([r.name, toString i, toString d] ++ reply))

end M36Measure

def main (args : List String) : IO Unit := do
  let [file, side] := args | throw (.userError "m36 FILE SIDE")
  let side ← IO.ofExcept (M36Measure.number side)
  for s in ← IO.FS.lines file do M36Measure.run side (← IO.ofExcept (M36Measure.readRequest s))
