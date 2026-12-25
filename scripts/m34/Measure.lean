import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Find

/-!
# The measurement of step M34 (doc/TASK-LEAN-AFTER-588.md, M34)

`m34 FILE SPLITS PIVOTS` runs the finder of `M34Find` on each request of FILE, on the rows that Lean builds from the original term, with these two budgets
for the whole tree. The files are those of `scripts/m30/cases.py`, and `cases.py` here writes two more of that form.

A line of the output: the name, the value, the reply, splits tried, simplex steps, microseconds, the size of the tree as splits, depth, lines and uses, and
the evidence: a tree, a point, or the reason of the stop. A tree is a derivation in the text of step M23, or `{j:k|T|U}` for a split.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M34Split (Tree)
open Cleap.Bridge.M34Find

namespace M34Measure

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

def showTree : Tree → String
  | .leaf D => ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])
  | .split j k T U => "{" ++ s!"{j}:{k}|{showTree T}|{showTree U}" ++ "}"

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

def evidence {n : Nat} {gs : List Con} : Reply n gs → String × String × String
  | .excluded T _ => let s := T.size; ("excluded", s!"{s.splits},{s.depth},{s.lines},{s.uses}", showTree T)
  | .point y .. => ("point", "-", toString y)
  | .stopped (.splits w) => ("stopped", "-", s!"splits, {showFinder w}")
  | .stopped (.finder w) => ("stopped", "-", showFinder w)
  | .stopped .noFraction => ("stopped", "-", "no fraction")

def report {n : Nat} {gs : List Con} (r : Request) (value : String) (run : Unit → Reply n gs × Work) : IO Unit := do
  let ((reply, work), t) ← timed run
  let (word, size, text) := evidence reply
  IO.println ("\t".intercalate [r.name, value, word, toString work.splits, toString work.pivots, toString t, size, text])

def run (lim : Limits) (r : Request) : IO Unit := do
  let e := query r.unknowns r.guards
  match r.value with
  | some v =>
    unless valueSystem .nil e (.ofNat v) = (r.unknowns, textRows r.unknowns r.guards v) do throw (.userError s!"{r.name}: other rows")
    report r (toString v) fun _ => seekValue lim .nil e (.ofNat v)
  | none =>
    unless system (numIx .nil) 0 e = (r.unknowns, r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do
      throw (.userError s!"{r.name}: other rows")
    report r "any" fun _ => seek lim .nil e

end M34Measure

def main (args : List String) : IO Unit := do
  let [file, splits, pivots] := args | throw (.userError "m34 FILE SPLITS PIVOTS")
  let lim := { splits := ← IO.ofExcept (M34Measure.number splits), pivots := ← IO.ofExcept (M34Measure.number pivots) }
  for r in ← M34Measure.requests file do M34Measure.run lim r
