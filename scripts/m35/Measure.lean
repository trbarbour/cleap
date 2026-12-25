import Cleap.Bridge.M21Client
import Cleap.Bridge.M35Chain

/-!
# The measurement of step M35 (doc/TASK-LEAN-AFTER-588.md, M35)

`m35 FILE LIMIT` takes out all unknowns of each request of FILE but the first, in every order, on the rows that Lean builds from the original term. LIMIT is
the driver's limit on rows. A line of FILE is a name, the number of unknowns and the guards.

A line of the output: the name, the order, the reply, and what goes with it:
  done         the numbers of rows after each step; the last rows; the least value of the first unknown up to 60 that they allow, as the point that
               `lift` makes from it, or `-`
  unsupported  the place, the number of unknowns out before, the row, the coefficient
  rows         the place, the number of unknowns out before, the rows needed
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M35Chain

namespace M35Measure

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

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showReply {rows : List Row} : Except Stop (Result rows) → List String
  | .ok r =>
    let point := (List.range 61).find? fun v => r.out.all fun row => decide (Cleap.Bridge.M29Range.value row [v] ≤ 0)
    ["done", commas r.chain.counts, ";".intercalate (r.out.map showRow), point.elim "-" fun v => commas (r.chain.lift [v])]
  | .error (.unsupported x after w) => ["unsupported", commas [x, after, w.row], toString w.coefficient]
  | .error (.rows x after needed) => ["rows", commas [x, after], toString needed]
  | .error (.absent x after) => ["absent", commas [x, after]]

def run (limit : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for order in orders n ((List.range n).drop 1) do
    IO.println ("\t".intercalate ([r.name, commas order] ++ showReply (Cleap.Bridge.M35Chain.run limit n order rows)))

end M35Measure

def main (args : List String) : IO Unit := do
  let [file, limit] := args | throw (.userError "m35 FILE LIMIT")
  let limit ← IO.ofExcept (M35Measure.number limit)
  for s in ← IO.FS.lines file do M35Measure.run limit (← IO.ofExcept (M35Measure.readRequest s))
