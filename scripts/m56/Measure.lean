import Cleap.Bridge.M21Client
import Cleap.Bridge.M56Scale

/-!
# The measurement of step M56 (doc/TASK-LEAN-AFTER-692.md, M56)

`m56 FILE WAY…` runs step M30's finder on each request of FILE, on the rows that Lean builds from the original term, for each WAY: `plain` as step M30 does, `scaled` on the
divided rows, with the reply turned into one about the original rows. FILE is as in step M30 (`scripts/m30/cases.py`).

A line of the output: the name, the value, the way, the reply, its rounds, simplex steps and facts, and the evidence: a derivation in the text of step M23, or a point, or the
reason of the stop.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound
open Cleap.Bridge.M56Scale (seekScaled seekScaledValue)

namespace M56Measure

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

def evidence {n : Nat} {gs : List Con} : Reply n gs → String × String
  | .excluded D _ => ("excluded", showDerivation D)
  | .point y .. => ("point", toString y)
  | .stopped .closed => ("stopped", "closed")
  | .stopped .rounds => ("stopped", "rounds")
  | .stopped .pivots => ("stopped", "pivots")
  | .stopped .facts => ("stopped", "facts")
  | .stopped (.refused w) => ("refused", reprStr w)

def report {n : Nat} {gs : List Con} (r : Request) (way : String) (run : Reply n gs × Work) : IO Unit := do
  let (word, text) := evidence run.1
  IO.println ("\t".intercalate [r.name, r.value.elim "any" toString, way, word, toString run.2.rounds, toString run.2.pivots, toString run.2.facts, text])

def run (way : String) (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  match r.value with
  | some v =>
    unless valueSystem .nil e (.ofNat v) = (r.unknowns, textRows r.unknowns r.guards v) do throw (.userError s!"{r.name}: other rows")
    match way with
    | "plain" => report r way (seekValue {} .nil e (.ofNat v))
    | "scaled" => report r way (seekScaledValue {} .nil e (.ofNat v))
    | _ => throw (.userError way)
  | none =>
    unless system (numIx .nil) 0 e = (r.unknowns, r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do
      throw (.userError s!"{r.name}: other rows")
    match way with
    | "plain" => report r way (seek {} .nil e)
    | "scaled" => report r way (seekScaled {} .nil e)
    | _ => throw (.userError way)

end M56Measure

def main (args : List String) : IO Unit := do
  let file :: ways := args | throw (.userError "m56 FILE WAY…")
  for r in ← M56Measure.requests file do for way in ways do M56Measure.run way r
