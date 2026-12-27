import Cleap.Bridge.M110Over

/-!
# The measurement of step M110 (doc/TASK-LEAN-AFTER-928.md, M110)

`m110 FILE` makes the first round of step M30's finder up to the bounds of all unknowns, for each request of FILE, by step M57's copy of its loops, which notes each operation. As in the finder,
a corner that is a solution ends the run. A line of the output is one operation, after the request: `pivot` for a step of the simplex method, with the digits of the table, those of the
denominator, of the longest number that the step made, of the new table, and step M57's bound; `ratio` for a comparison of ratios, with the digits of the table, of its longest product, and the bound.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M57Bits

namespace M110Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

/-- All operations of the first round, the first one first. The limit is larger than any number here. -/
def operations (n : Nat) (rows : List Row) : List Op :=
  let gs : List Con := rows.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  let facts : List (Src × Row) := rows.zipIdx.map fun (r, i) => (.row i, r)
  let g := Gauge.all 1000000
  let run := match g.settle 1000 (start n facts) [] with
    | .ok ((.reached t, fuel), s) => match (t.corner n).bind (tryPoint n gs) with
      | some _ => s
      | none => match g.bounds n gs 60 (List.range n) fuel t ⟨[], facts, false⟩ s with
        | .ok (_, s) | .error (_, s) => s
    | .ok (_, s) | .error (_, s) => s
  run.reverse

def report (name : String) : Op → IO Unit
  | op@(.ratio t _) => IO.println ("\t".intercalate (name :: "ratio" :: [Tab.size t, longest op.touched, op.need].map toString))
  | op@(.pivot t p q) => IO.println ("\t".intercalate (name :: "pivot" :: [Tab.size t, len t.den, longest op.touched, Tab.size (t.pivot p q), op.need].map toString))

end M110Measure

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "m110 FILE")
  for s in ← IO.FS.lines file do
    let [name, n, rows] := s.splitOn "\t" | throw (.userError s)
    let rows ← IO.ofExcept ((rows.splitOn ";").mapM M110Measure.readRow)
    (M110Measure.operations (← IO.ofExcept (M110Measure.number n)) rows).forM (M110Measure.report name)
