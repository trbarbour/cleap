import Cleap.Bridge.M21Client
import Cleap.Bridge.M124Retry

/-!
# The measurement of step M124 (doc/TASK-LEAN-AFTER-976.md, M124)

`m124 FILE STEPS DIVISORS WAY...` runs finders on each request of FILE, on the rows that Lean builds from the original term, with a budget of simplex steps and divisors. A WAY is `scan`, the guards as
they are, or `divided`, the guards divided by step M56, both as step M106 has them, or a plan of `M124Retry`: `shared`, `quarter` and `half` for a kept part, and `extra`. A `2` after `scan` or
`divided` is the double budget. A line of the output: the name, the way, the reply, the steps and divisors of the first search, those of the second one (`-` if there was none), microseconds, and the
evidence as in `scripts/m106`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop)
open Cleap.Bridge.M46Allow (Found Limits Work)
open Cleap.Bridge

namespace M124Measure

inductive Way where
  | scan | divided
  | twice (w : Way)
  | plan (p : M124Retry.Plan)

def Way.read : String → Except String Way
  | "scan" => .ok .scan
  | "divided" => .ok .divided
  | "scan2" => .ok (.twice .scan)
  | "divided2" => .ok (.twice .divided)
  | "shared" => .ok (.plan M124Retry.shared)
  | "quarter" => .ok (.plan (M124Retry.reserved 4))
  | "half" => .ok (.plan (M124Retry.reserved 2))
  | "extra" => .ok (.plan M124Retry.extra)
  | s => .error s!"not a way: {s}"

def Way.find (w : Way) (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × M124Retry.Spent := match w with
  | .scan => let (r, w) := M106Order.find M106Order.scan lim n gs; (r, ⟨w, none⟩)
  | .divided => let (r, w) := M106Order.findPrimitive M106Order.scan lim n gs; (r, ⟨w, none⟩)
  | .twice w => w.find { lim with pivots := 2 * lim.pivots, divisors := 2 * lim.divisors } n gs
  | .plan p => M124Retry.retry M106Order.scan p lim n gs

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

def showWork : Option Work → List String
  | some w => [toString w.pivots, toString w.divisors]
  | none => ["-", "-"]

def run (ways : List (String × Way)) (steps divisors : Nat) (s : String) : IO Unit := do
  let [name, n, rows] := s.splitOn "\t" | throw (.userError s)
  let n ← IO.ofExcept (number n)
  let guards : Guards ← IO.ofExcept ((rows.splitOn ";").mapM readRow)
  let (m, gs) := system (numIx .nil) 0 (query n guards)
  unless m = n ∧ gs = guards.zipIdx.map (fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do throw (.userError s!"{name}: other rows")
  for (word, way) in ways do
    let ((reply, w), t) ← timed fun _ => let (r, w) := way.find { rounds := 8, pivots := steps, facts := 60, divisors } m gs; (showFound r, w)
    IO.println ("\t".intercalate ([name, word, reply.1] ++ showWork (some w.first) ++ showWork w.second ++ [toString t, reply.2]))

end M124Measure

def main (args : List String) : IO Unit := do
  match args with
  | file :: steps :: divisors :: ways =>
    let ways ← IO.ofExcept (ways.mapM fun w => (M124Measure.Way.read w).map (w, ·))
    let steps ← IO.ofExcept (M124Measure.number steps)
    let divisors ← IO.ofExcept (M124Measure.number divisors)
    for s in ← IO.FS.lines file do M124Measure.run ways steps divisors s
  | _ => throw (.userError "m124 FILE STEPS DIVISORS WAY...")
