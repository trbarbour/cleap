import Cleap.Bridge.M21Client
import Cleap.Bridge.M55Shared

/-!
# The measurement of step M55 (doc/TASK-LEAN-AFTER-654.md, M55)

`m55 FILE CASES` takes each unknown but the first out of each request of FILE, with the divisors 2, 3 and 4 where step M36 can do it, as `m45` does. It then
searches in two ways, each from the start: step M45's search with at most CASES cases, and one derivation for all cases. A line of FILE is a name, the number
of unknowns and the guards. A line of the output has, with tabs between:

  the name, the place, the divisor;
  step M45: `point`, `excluded` or `stopped`; the evidence as `m45` writes it; the cases; the steps of the simplex method; the time to find it; the time of
  the check, if it is an exclusion;
  the loose rows: `shared`, `point` (one that the needs allow too), `loose` (one that they don't allow) or `stopped`; the derivation or the point; the steps;
  the time to find it; the time of the check;
  what `settle` says: `point`, `shared`, `cases` or `stopped`;
  step M30's finder on the rows before any unknown is taken out: `point`, `excluded` or `stopped`.

The times are in nanoseconds, each the least of five runs.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Line Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M45Lazy
open Cleap.Bridge.M55Shared

namespace M55Measure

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

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={commas l.says.1}:{l.says.2}"

/-- The form that `scripts/m26/join.py` reads. -/
def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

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

def one (cap d n : Nat) (rows : List Row) (qs : List Need) : IO (List String) := do
  let lim : Limits := { cases := cap }
  let ((r, w), t) ← timed fun _ => cover lim d n qs
  let said ← match r with
    | .point y .. => pure ["point", commas y, "0"]
    | .excluded es _ => do
      let (ok, t') ← timed fun _ => (check d n qs es).isNone
      unless ok do throw (.userError "refused")
      pure ["excluded", " ".intercalate (es.map fun e => s!"{commas e.remainders}@{showDerivation e.proof}"), toString t']
    | .stopped _ => pure ["stopped", "", "0"]
  let ((r', w'), t') ← timed fun _ => Cleap.Bridge.M30Bound.find lim.one n (looseRows d qs)
  let said' ← match r' with
    | .excluded D _ => do
      let (ok, t'') ← timed fun _ => shared d n qs D
      unless ok do throw (.userError "refused")
      pure ["shared", showDerivation D, toString t'']
    | .point y .. => pure [if AllHold d qs y then "point" else "loose", commas y, "0"]
    | .stopped _ => pure ["stopped", "", "0"]
  let final := match (settle lim d n qs).1 with
    | .point .. => "point"
    | .shared .. => "shared"
    | .cases .. => "cases"
    | .stopped _ => "stopped"
  let direct := match (Cleap.Bridge.M30Bound.find lim.one (n + 1) (Cleap.Bridge.M29Range.consOf rows)).1 with
    | .point .. => "point"
    | .excluded .. => "excluded"
    | .stopped _ => "stopped"
  return said.take 2 ++ [toString w.cases, toString w.pivots, toString t] ++ said.drop 2 ++ said'.take 2 ++ [toString w'.pivots, toString t'] ++ said'.drop 2 ++ [final, direct]

def run (cap : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for i in (List.range n).drop 1 do
    for d in [2, 3, 4] do
      if let .ok p := takeOut d n i rows then
        IO.println ("\t".intercalate ([r.name, toString i, toString d] ++ (← one cap d (n - 1) rows (needs d p))))

end M55Measure

def main (args : List String) : IO Unit := do
  let [file, cap] := args | throw (.userError "m55 FILE CASES")
  let cap ← IO.ofExcept (M55Measure.number cap)
  for s in ← IO.FS.lines file do M55Measure.run cap (← IO.ofExcept (M55Measure.readRequest s))
