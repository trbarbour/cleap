import Cleap.Bridge.M21Client
import Cleap.Bridge.M43Order

/-!
# The measurement of step M43 (doc/TASK-LEAN-AFTER-625.md, M43)

`m43 FILE ROWS LINKS` takes out all unknowns of each request of FILE but the first, on the rows that Lean builds from the original term, with the limits ROWS
and LINKS. A line of FILE is a name, the number of unknowns and the guards.

There are four lines for each request, for the reaches `one` and `all` with the policies `inOrder` and `fewest`. A line has the name, the reach, the policy,
the links that were tried, the reply, and what goes with it:
  order      the order; the numbers of rows after each link; the last rows; the least value of the first unknown up to 60 that they allow, as the point that
             `lift` makes from it, or `-`
  exhausted  the two numbers of refusals
  links
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M43Order

namespace M43Measure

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

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showAnswer {limit n : Nat} {hidden : List Nat} {rows : List Row} : Answer limit n hidden rows → List String
  | .chain xs _ r _ =>
    let point := (List.range 61).find? fun v => r.out.all fun row => decide (Cleap.Bridge.M29Range.value row [v] ≤ 0)
    ["order", commas xs, commas r.chain.counts, ";".intercalate (r.out.map showRow), point.elim "-" fun v => commas (r.chain.lift [v])]
  | .exhausted u w => ["exhausted", toString u, toString w]
  | .links => ["links"]
  | .places => ["places"]

def run (limit links : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for (reach, t) in [("one", Reach.one), ("all", Reach.all)] do
    for (policy, pol) in [("inOrder", inOrder), ("fewest", fewest)] do
      let (answer, tried) := find pol t limit links n ((List.range n).drop 1) rows
      IO.println ("\t".intercalate ([r.name, reach, policy, toString tried] ++ showAnswer answer))

end M43Measure

def main (args : List String) : IO Unit := do
  let [file, limit, links] := args | throw (.userError "m43 FILE ROWS LINKS")
  let limit ← IO.ofExcept (M43Measure.number limit)
  let links ← IO.ofExcept (M43Measure.number links)
  for s in ← IO.FS.lines file do M43Measure.run limit links (← IO.ofExcept (M43Measure.readRequest s))
