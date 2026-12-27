import Cleap.Bridge.M21Client
import Cleap.Bridge.M106Order

/-!
# The measurement of step M106 (doc/TASK-LEAN-AFTER-928.md, M106)

`m106 FILE ORDER ALLOWANCE` runs a finder on each request of FILE, on the rows that Lean builds from the original term. ORDER is `old`, step M46's finder, one of the
orders `scan`, `row`, `front`, `wait` of `M106Order`, or `divided` and `both`, the orders `scan` and `wait` on the rows divided by step M56. A line of the output: the name, the reply, rounds,
simplex steps, facts, divisors, microseconds, and the evidence: a derivation in the text of step M23, a point, or the reason of the stop, with `short` in front where a
divisor was missed.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop)
open Cleap.Bridge.M46Allow (Found Limits Work)
open Cleap.Bridge

namespace M106Measure

inductive Way where
  | old
  | ordered (o : M106Order.Order)
  | divided (o : M106Order.Order)

def Way.read : String → Except String Way
  | "old" => .ok .old
  | "scan" => .ok (.ordered M106Order.scan)
  | "row" => .ok (.ordered M106Order.row)
  | "front" => .ok (.ordered M106Order.front)
  | "wait" => .ok (.ordered M106Order.wait)
  | "divided" => .ok (.divided M106Order.scan)
  | "both" => .ok (.divided M106Order.wait)
  | s => .error s!"not an order: {s}"

def Way.find (w : Way) (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × Work := match w with
  | .old => M46Allow.find lim n gs
  | .ordered o => M106Order.find o lim n gs
  | .divided o => M106Order.findPrimitive o lim n gs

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

def showStop : Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

def showFound {n : Nat} {gs : List Con} : Found n gs → String × String
  | .replied (.excluded D _) => ("excluded", showDerivation D)
  | .replied (.point y ..) => ("point", toString y)
  | .replied (.stopped w) => ("stopped", showStop w)
  | .short m w => ("stopped", s!"short {showSrc m.fact}/{m.divisor} {showStop w}")

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def run (way : Way) (allowance : Nat) (s : String) : IO Unit := do
  let [name, n, rows] := s.splitOn "\t" | throw (.userError s)
  let n ← IO.ofExcept (number n)
  let guards : Guards ← IO.ofExcept ((rows.splitOn ";").mapM readRow)
  let (m, gs) := system (numIx .nil) 0 (query n guards)
  unless m = n ∧ gs = guards.zipIdx.map (fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do throw (.userError s!"{name}: other rows")
  let ((reply, w), t) ← timed fun _ => let (r, w) := way.find { rounds := 8, pivots := 1000, facts := 60, divisors := allowance } m gs; (showFound r, w)
  IO.println ("\t".intercalate [name, reply.1, toString w.rounds, toString w.pivots, toString w.facts, toString w.divisors, toString t, reply.2])

end M106Measure

def main (args : List String) : IO Unit := do
  match args with
  | [file, way, allowance] =>
    let way ← IO.ofExcept (M106Measure.Way.read way)
    let allowance ← IO.ofExcept (M106Measure.number allowance)
    for s in ← IO.FS.lines file do M106Measure.run way allowance s
  | _ => throw (.userError "m106 FILE old|scan|row|front|wait|divided|both ALLOWANCE")
