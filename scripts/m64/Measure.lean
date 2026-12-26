import Cleap.Bridge.M21Client
import Cleap.Bridge.M64Order

/-!
# The measurement of step M64 (doc/TASK-LEAN-AFTER-692.md, M64)

`m64 FILE LIMIT SIDE` takes all unknowns of each request of FILE but the first out, on the rows that Lean builds from the original term. LIMIT is the driver's
limit on rows. A line of FILE is a name, the number of unknowns and the guards. There are two kinds of lines in the output:

  order   the name; the way to clean; the order; whether it comes to the end; the most binary digits of a number in a row; the kept places; what is left, `r` for
          a row and `p` for a condition on remainders after the magnitude; for each point below SIDE the completed point, or `-`
  choice  the name; the way to clean; the policy; the reach; what the search says; the links that it computed; the order; whether it comes to the end
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M42Thin (pointwise)
open Cleap.Bridge.M43Order (Reach)
open Cleap.Bridge.M52Norm (Cleaner ofRule around)
open Cleap.Bridge.M53Mixed (End)
open Cleap.Bridge.M64Order

namespace M64Measure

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

def showEnd {m : Nat} {rows : List Row} : End m rows → String
  | .residual _ _ l _ _ => ";".intercalate (toString l.magnitude :: l.needs.map showNeed)
  | _ => ";".intercalate (rows.map fun r => showNeed (.row r))

def showPath {C : Cleaner} : {n : Nat} → {rows : List Row} → Path C n rows → String
  | _, _, .stop o => showEnd o.fin
  | _, _, .next _ _ rest => showPath rest

def digits (rows : List Row) : Nat := (rows.flatMap fun r => r.2 :: r.1).foldl (fun b z => max b (bits z)) 0

/-- The most digits in a row, as it is made or cleaned. -/
def peak (C : Cleaner) (limit : Nat) : (order names : List Nat) → List Row → Nat
  | [], _, rows => max (digits rows) (digits (C.clean rows))
  | x :: order, names, rows => max (max (digits rows) (digits (C.clean rows))) <| match ahead limit names (C.clean rows) x with
    | some next => peak C limit order (names.erase x) next
    | none => 0

def ways : List (String × Cleaner) := [("asis", asIs), ("divided", divided), ("compared", ofRule pointwise), ("around", around pointwise)]

def policies : List (String × Policy) := [("written", .written), ("rows", .rows), ("bits", .bits)]

def showFound : Found → String
  | .all _ => "all"
  | .dead _ => "dead"
  | .spent _ => "spent"

def yes (b : Bool) : String := if b then "1" else "0"

def run (limit side : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  let hidden := (List.range n).drop 1
  for (way, C) in ways do
    for order in orders n hidden do
      let p := Cleap.Bridge.M64Order.run C limit n order rows
      let found := (points side p.size).map fun y => if p.Holds y then commas (p.lift y) else "-"
      IO.println ("\t".intercalate ["order", r.name, way, commas order, yes p.complete, toString (peak C limit order (List.range n) rows), commas p.kept, showPath p,
        ";".intercalate found])
    for (name, policy) in policies do
      for (reached, reach) in [("one", Reach.one), ("all", Reach.all)] do
        let a := find C policy reach limit 10000 n hidden rows
        IO.println ("\t".intercalate ["choice", r.name, way, name, reached, showFound a.found, toString a.used, commas a.order, yes a.path.complete])

end M64Measure

def main (args : List String) : IO Unit := do
  let [file, limit, side] := args | throw (.userError "m64 FILE LIMIT SIDE")
  let limit ← IO.ofExcept (M64Measure.number limit)
  let side ← IO.ofExcept (M64Measure.number side)
  for s in ← IO.FS.lines file do M64Measure.run limit side (← IO.ofExcept (M64Measure.readRequest s))
