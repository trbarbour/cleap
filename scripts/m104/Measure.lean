import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M92Joint
import Cleap.Bridge.M104Work

/-!
# The measurement of step M104 (doc/TASK-LEAN-AFTER-867.md, M104)

`m104 FILE BITS WAY` runs step M92's finder on each request of FILE, with one limit for all numbers. WAY says what the notes read before each simplex step: `none`, `steps`, `entries`, `glance` or `scan`. A line of the output: the name,
nanoseconds, how the search ended, the rounds that began, steps, divisors, and the tally: steps, entries, entries with long numbers, and those times the square of their length.

`m104 FILE BITS each` repeats single steps of the first 60 requests. A line: the name, picoseconds for one step, both looks as entries and bits, the counted work, and its guaranteed bound.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Tab Eqn)
open Cleap.Bridge.M57Bits (Op)
open Cleap.Bridge.M92Joint (Notes)
open Cleap.Bridge.M104Work
open Cleap.Bridge

namespace M104Measure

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
  let [name, "any", n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

inductive Way where
  | none | steps | entries | glance | scan

def Way.read : String → Except String Way
  | "none" => .ok .none
  | "steps" => .ok .steps
  | "entries" => .ok .entries
  | "glance" => .ok .glance
  | "scan" => .ok .scan
  | s => .error s!"not a way: {s}"

/-- The notes of a predictor. They see an operation before it is done. -/
def watch (look : Tab → Eqn → Nat → Tally → Tally) : Notes Tally Unit where
  start _ a := a
  op o a := match o with
    | .pivot t p q => look t p q a
    | .ratio .. => a
  event _ s := s

def Way.notes : Way → Notes Tally Unit
  | .none => ⟨fun _ a => a, fun _ a => a, fun _ s => s⟩
  | .steps => watch fun _ _ _ a => { a with steps := a.steps + 1 }
  | .entries => watch fun t _ _ a => { a with steps := a.steps + 1, entries := a.entries + M104Work.entries t }
  | .glance => watch fun t p q a => a.add (M104Work.glance t p q)
  | .scan => watch fun t _ _ a => a.add (M104Work.scan t)

def limits (bits : Nat) : M92Joint.Limits := { divisors := 500, second := some 500, caps := { table := bits, rounds := bits, final := bits } }

/-- How a search ended, without its evidence. -/
def ended {n : Nat} {gs : List Con} : M92Joint.Found n gs → String
  | .sums (.told (.whole (.replied (.excluded D _)))) => s!"excluded {D.lines.length}"
  | .sums (.told (.whole (.replied (.point y ..)))) => s!"point {y}"
  | .sums (.wide ..) => "wide"
  | .sums _ => "stopped"
  | .table .. => "table"

def rowsOf (r : Request) : Nat × List Con := system (numIx .nil) 0 (query r.unknowns r.guards)

def run (way : Way) (bits : Nat) (r : Request) : IO Unit := do
  let (n, gs) := rowsOf r
  let lim := limits bits
  let w := way.notes
  let (e, t) ← timed fun _ => M92Joint.find n gs lim w {} ()
  let a := e.first.ending
  let count := fun {σ : Type} (x : M92Joint.End n gs σ Tally Unit) => match x.way with
    | .met (.reply (.stopped .rounds)) => lim.rounds
    | _ => lim.rounds - x.rounds + 1
  let (began, steps, divisors, tally) := match e.second with
    | none => (count a, lim.pivots - a.pivots, lim.divisors - a.divisors, a.last.tables)
    | some b => (count a + count b.ending, lim.pivots - b.ending.pivots, lim.divisors - a.divisors + (500 - b.ending.divisors), b.ending.last.tables)
  IO.println ("\t".intercalate ([r.name, toString t, ended e.found] ++ [began, steps, divisors, tally.steps, tally.entries, tally.long, tally.square].map toString))

/-! ## Single steps -/

def gather : Notes (List (Tab × Eqn × Nat)) Unit where
  start _ a := a
  op o a := match o with
    | .pivot t p q => (t, p, q) :: a
    | .ratio .. => a
  event _ s := s

/-- Twenty times the same step. -/
@[noinline] def again (t : Tab) (p : Eqn) (q : Nat) : IO Unit := do
  for _ in [0:20] do
    let u ← force fun _ => t.pivot p q
    if u.columns.length = 1000000 then IO.println "a million columns"

def each (bits : Nat) (r : Request) : IO Unit := do
  let (n, gs) := rowsOf r
  let e := M92Joint.find n gs (limits bits) gather [] ()
  let steps := (e.second.map (·.ending.last.tables)).getD e.first.ending.last.tables
  for (t, p, q) in steps.reverse.take 40 do
    let mut least := 0
    for i in [0:5] do
      let ((), ns) ← (do let t0 ← IO.monoNanosNow; again t p q; let t1 ← IO.monoNanosNow; pure ((), t1 - t0))
      least := if i = 0 then ns else min least ns
    let g := glance t p q
    let s := scan t
    IO.println ("\t".intercalate (r.name :: [least * 50, g.entries, g.bits, s.bits, stepWork t p q, most t.eqns.length t.columns.length bits].map toString))

end M104Measure

open M104Measure in
def main (args : List String) : IO Unit := do
  let [file, bits, way] := args | throw (.userError "m104 FILE BITS none|steps|entries|glance|scan|each")
  let bits ← IO.ofExcept (number bits)
  let requests ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)
  if way == "each" then for r in requests.toList.take 60 do each bits r
  else
    let way ← IO.ofExcept (Way.read way)
    for r in requests do run way bits r
