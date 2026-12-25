import Cleap.Bridge.M21Client
import Cleap.Bridge.M30Bound

/-!
# The measurement of step M30 (doc/TASK-LEAN-AFTER-562.md, M30)

`m30 FILE` runs the finder of `M30Bound` on each request of FILE, on the rows that Lean builds from the original term. A line of FILE has a
name, a number as the requested value or `any`, how many unknowns, and the guards as `c,c,c:k;…`. `cases.py` writes such files.

A line of the output: the name, the value, the reply, its rounds, simplex steps and facts, microseconds, and the evidence: a derivation in the text of
step M23, or a point, or the reason of the stop.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound

namespace M30Measure

/-! ## Text -/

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

def evidence {n : Nat} {gs : List Con} : Reply n gs → String × String
  | .excluded D _ => ("excluded", showDerivation D)
  | .point y .. => ("point", toString y)
  | .stopped .closed => ("stopped", "closed")
  | .stopped .rounds => ("stopped", "rounds")
  | .stopped .pivots => ("stopped", "pivots")
  | .stopped .facts => ("stopped", "facts")
  | .stopped (.refused w) => ("refused", reprStr w)

def report {n : Nat} {gs : List Con} (r : Request) (value : String) (run : Unit → Reply n gs × Work) : IO Unit := do
  let ((reply, work), t) ← timed run
  let (word, text) := evidence reply
  IO.println ("\t".intercalate [r.name, value, word, toString work.rounds, toString work.pivots, toString work.facts, toString t, text])

def run (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  match r.value with
  | some v =>
    unless valueSystem .nil e (.ofNat v) = (r.unknowns, textRows r.unknowns r.guards v) do throw (.userError s!"{r.name}: other rows")
    report r (toString v) fun _ => seekValue {} .nil e (.ofNat v)
  | none =>
    unless system (numIx .nil) 0 e = (r.unknowns, r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do
      throw (.userError s!"{r.name}: other rows")
    report r "any" fun _ => seek {} .nil e

end M30Measure

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "m30 FILE")
  for r in ← M30Measure.requests file do M30Measure.run r
