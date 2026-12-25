import Cleap.Bridge.M21Client
import Cleap.Bridge.M42Thin

/-!
# The measurement of step M42 (doc/TASK-LEAN-AFTER-625.md, M42)

`m42 FILE LIMIT` takes out all unknowns of each request of FILE but the first, in every order, on the rows that Lean builds from the original term: once with
step M35's driver, and once with each rule of step M42. LIMIT is the drivers' limit on rows. A line of FILE is a name, the number of unknowns and the guards,
as in step M35.

A line of the output: the name, the order, the rule (`plain` is step M35's driver), the reply, and what goes with it:
  done         the numbers of rows at the start and after each link, as `made/left`; the last rows; the least value of the first unknown up to 60 that they
               allow, as the point that `lift` makes from it, or `-`
  unsupported  the place, the number of unknowns out before, the row, the coefficient
  rows         the place, the number of unknowns out before, the rows needed
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M42Thin

namespace M42Measure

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

def showStop : Cleap.Bridge.M35Chain.Stop → List String
  | .unsupported x after w => ["unsupported", commas [x, after, w.row], toString w.coefficient]
  | .rows x after needed => ["rows", commas [x, after], toString needed]
  | .absent x after => ["absent", commas [x, after]]

def showDone (counts : List (Nat × Nat)) (out : List Row) (lift : List Nat → List Nat) : List String :=
  let point := (List.range 61).find? fun v => out.all fun row => decide (Cleap.Bridge.M29Range.value row [v] ≤ 0)
  ["done", commas (counts.map fun c => s!"{c.1}/{c.2}"), ";".intercalate (out.map showRow), point.elim "-" fun v => commas (lift [v])]

def rules : List (String × Rule) := [("duplicates", duplicates), ("weaker", weaker), ("natural", natural), ("simple", simple), ("pointwise", pointwise)]

def run (limit : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for order in orders n ((List.range n).drop 1) do
    let say (rule : String) (reply : List String) : IO Unit := IO.println ("\t".intercalate ([r.name, commas order, rule] ++ reply))
    say "plain" (match Cleap.Bridge.M35Chain.run limit n order rows with
      | .ok r => showDone ((rows.length :: r.chain.counts).map fun k => (k, k)) r.out r.chain.lift
      | .error s => showStop s)
    for (name, rule) in rules do
      say name (match Cleap.Bridge.M42Thin.run rule limit n order rows with
        | .ok r => showDone r.counts r.out r.chain.lift
        | .error s => showStop s)

end M42Measure

def main (args : List String) : IO Unit := do
  let [file, limit] := args | throw (.userError "m42 FILE LIMIT")
  let limit ← IO.ofExcept (M42Measure.number limit)
  for s in ← IO.FS.lines file do M42Measure.run limit (← IO.ofExcept (M42Measure.readRequest s))
