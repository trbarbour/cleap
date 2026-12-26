import Cleap.Bridge.M21Client
import Cleap.Bridge.M59Memo

/-!
# The measurement of step M59 (doc/TASK-LEAN-AFTER-692.md, M59)

`m59 FILE ROWS LINKS` takes out all unknowns of each request of FILE but the first, on the rows that Lean builds from the original term, with the limits ROWS
and LINKS. A line of FILE is a name, the number of unknowns and the guards.

There are three lines for each request: step M43's full search (`plain`), and the one with a memory, for the rows as they come (`asIs`) and in any order (`anyOrder`). All
take the unknown that leaves the fewest rows first. A line has the name, the kind, the reply (an order, `exhausted` or `links`), the links that were tried, the
entries of the memory and their rows, and the time in nanoseconds, the least of five runs. Each run starts with an empty memory.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M43Order hiding search find tries Answer
open Cleap.Bridge.M59Memo

namespace M59Measure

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

/-- The result, and the least time of five runs. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let once : IO (α × Nat) := do
    let t ← IO.monoNanosNow
    let a ← IO.lazyPure f
    return (a, (← IO.monoNanosNow) - t)
  let mut best ← once
  for _ in List.range 4 do
    let next ← once
    if next.2 < best.2 then best := next
  return best

def run (limit links : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  let hidden := (List.range n).drop 1
  let ((a, l), t) ← timed fun _ => Cleap.Bridge.M43Order.find fewest .all limit links n hidden rows
  let said := match a with
    | .chain xs .. => commas xs
    | .exhausted .. => "exhausted"
    | .links => "links"
    | .places => "places"
  IO.println ("\t".intercalate [r.name, "plain", said, toString l, "0", "0", toString t])
  for (kind, cmp) in [("asIs", asIs), ("anyOrder", anyOrder)] do
    let ((a, l, m), t) ← timed fun _ => find cmp fewest limit links n hidden rows
    let said := match a with
      | .chain xs .. => commas xs
      | .exhausted .. => "exhausted"
      | .links => "links"
      | .places => "places"
    let stored := m.entries.foldl (fun k e => k + e.rows.length) 0
    IO.println ("\t".intercalate [r.name, kind, said, toString l, toString m.entries.length, toString stored, toString t])

end M59Measure

def main (args : List String) : IO Unit := do
  let [file, limit, links] := args | throw (.userError "m59 FILE ROWS LINKS")
  let limit ← IO.ofExcept (M59Measure.number limit)
  let links ← IO.ofExcept (M59Measure.number links)
  for s in ← IO.FS.lines file do M59Measure.run limit links (← IO.ofExcept (M59Measure.readRequest s))
