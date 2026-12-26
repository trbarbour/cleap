import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M41Pair

/-!
# The measurement of step M41 (doc/TASK-LEAN-AFTER-625.md, M41)

`m41 FILE AIM FACTS` runs the finder of `M41Pair` on each request of FILE, on the rows that Lean builds from the original term, with 8 rounds and 2,000 simplex
steps. AIM is what it bounds besides the unknowns from above: `both`, `pairs`, `lower`, or `none`. The files have the form of `scripts/m30/cases.py`.

A line of the output: the name, the value, the reply, rounds, simplex steps, facts, microseconds, the lines of the derivation and the rows named in them,
and the evidence: a derivation in the text of step M23, a point, or the reason of the stop.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M41Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={",".intercalate (l.says.1.map toString)}:{l.says.2}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

structure Request where
  name : String
  /-- Without a number, any value is asked for. -/
  value : Option Nat
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, value, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def requests (file : String) : IO (Array Request) := do
  (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)

/-! ## The run -/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def showFinder : Cleap.Bridge.M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

def run (lim : M41Pair.Limits) (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  let ((reply, w), t) ← timed fun _ => M41Pair.find lim n gs
  let (word, size, text) := match reply with
    | .excluded D _ => ("excluded", s!"{D.lines.length},{(M34Split.Tree.leaf D).size.uses}", showDerivation D)
    | .point y .. => ("point", "-", toString y)
    | .stopped w => ("stopped", "-", showFinder w)
  IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", word, toString w.rounds, toString w.pivots, toString w.facts, toString t, size, text])

end M41Measure

def main (args : List String) : IO Unit := do
  let [file, aim, facts] := args | throw (.userError "m41 FILE both|pairs|lower|none FACTS")
  let (pairs, lower) ← match aim with
    | "both" => pure (true, true)
    | "pairs" => pure (true, false)
    | "lower" => pure (false, true)
    | "none" => pure (false, false)
    | _ => throw (.userError s!"not an aim: {aim}")
  let lim : M41Pair.Limits := { pairs, lower, facts := ← IO.ofExcept (M41Measure.number facts) }
  for r in ← M41Measure.requests file do M41Measure.run lim r
