import Cleap.Bridge.M21Client
import Cleap.Bridge.M76Loop

/-!
# The measurement of step M76 (doc/TASK-LEAN-AFTER-754.md, M76)

`m76 FILE WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term. WAY is `old`, step M30's finder, `m57-DIGITS`, step
M57's, or `m76-DIGITS`, the one of `M76Loop`. A line of the output: the name, the value, the reply, rounds, simplex steps, facts, nanoseconds, and the
evidence, or the reason of the halt.

`m76 FILE sizes` gives the numbers of a run without a limit: the name, the value, the reply, the digits of the first starting table and of the longest later one,
the starting tables, the operations, their largest bound, the longest number in a table and in an operation, and for an exclusion the longest number in its lines
and the longest product of its sums. `m76 FILE corner DIGITS` runs the first phase of one round in both steps: the name, the digits of the table, and the two ends.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Limits Work Tab start)
open Cleap.Bridge.M57Bits (Gauge Op len longest)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge

namespace M76Measure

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

def Request.asked (r : Request) : String := (r.value.map toString).getD "any"

def readRequest (s : String) : Except String Request := do
  let [name, value, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def requests (file : String) : IO (Array Request) := do
  (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)

/-! ## The runs -/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def showStop : M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

def showReply {n : Nat} {gs : List Con} : Reply n gs → String × String
  | .excluded D _ => ("excluded", showDerivation D)
  | .point y .. => ("point", toString y)
  | .stopped w => ("stopped", showStop w)

def showStep : M57Bits.Halt → String
  | .long need => s!"long {need}"
  | .zero => "zero"

def showHalt : M76Loop.Halt → String
  | .start size => s!"start {size}"
  | .step h => showStep h

/-- The rows, as the term gives them. They must be those of the file. -/
def rowsOf (r : Request) : IO (Nat × List Con) := do
  let e := query r.unknowns r.guards
  let (n, gs) := match r.value with
    | some v => valueSystem .nil e (.ofNat v)
    | none => system (numIx .nil) 0 e
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  unless n = r.unknowns ∧ gs = text do throw (.userError s!"{r.name}: other rows")
  return (n, gs)

inductive Way where
  | old
  /-- Step M57's finder. -/
  | steps (digits : Nat)
  /-- This step's. -/
  | tables (digits : Nat)

def Way.read (s : String) : Except String Way := match s.splitOn "-" with
  | ["old"] => .ok .old
  | ["m57", d] => .steps <$> number d
  | ["m76", d] => .tables <$> number d
  | _ => .error s!"not a way: {s}"

def run (way : Way) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let ((reply, w), t) ← timed fun _ => match way with
    | .old => let (r, w) := M30Bound.find {} n gs; (showReply r, w)
    | .steps digits => match M57Bits.find (Gauge.plain digits) () {} n gs with
      | .ok ((r, w), _) => (showReply r, w)
      | .error (h, _) => (("halted", showStep h), ⟨0, 0, 0⟩)
    | .tables digits => match M76Loop.find (Meter.plain digits) () {} n gs with
      | .ok ((r, w), _) => (showReply r, w)
      | .error (h, _) => (("halted", showHalt h), ⟨0, 0, 0⟩)
  IO.println ("\t".intercalate [r.name, r.asked, reply.1, toString w.rounds, toString w.pivots, toString w.facts, toString t, reply.2])

/-! ## The size of the numbers -/

/-- What a run without a limit works with. -/
structure Peak where
  /-- The digits of the first starting table, and of the longest later one. -/
  first : Option Nat := none
  later : Nat := 0
  starts : Nat := 0
  ops : Nat := 0
  need : Nat := 0
  /-- The longest number in a table, and in an operation. -/
  table : Nat := 0
  made : Nat := 0

def Peak.op (o : Op) (z : Peak) : Peak :=
  let z := { z with ops := z.ops + 1, need := max o.need z.need, made := max (longest o.touched) z.made }
  match o with
  | .pivot t p q => { z with table := max (M57Bits.Tab.size (t.pivot p q)) z.table }
  | .ratio .. => z

def Peak.begin (t : Tab) (z : Peak) : Peak :=
  let size := M57Bits.Tab.size t
  let z := { z with starts := z.starts + 1, table := max size z.table }
  match z.first with
  | none => { z with first := some size }
  | some _ => { z with later := max size z.later }

def everything : Meter Peak := ⟨⟨1000000, Peak.op⟩, Peak.begin⟩

/-- The longest number in the lines of a derivation, and the longest product when they are worked out: a multiplier times a number of the row that it takes. -/
def evidence (n : Nat) (gs : List Con) (D : Derivation) : Nat × Nat :=
  let row (s : Src) : List Int := match M23Round.find n gs D.lines D.lines.length s with
    | .ok r => r.2 :: r.1
    | .error _ => []
  (longest (D.lines.flatMap fun l => l.says.2 :: l.says.1),
    longest (D.lines.flatMap fun l => match l.how with
      | .sum ps => ps.flatMap fun (p : Int × Src) => (row p.2).map (p.1 * ·)
      | .div .. => []))

def sizes (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  match M76Loop.find everything {} {} n gs with
  | .error (h, _) => throw (.userError s!"{r.name}: {showHalt h}")
  | .ok ((reply, _), z) =>
    let (said, summed) := match reply with
      | .excluded D _ => evidence n gs D
      | _ => (0, 0)
    IO.println ("\t".intercalate ([r.name, r.asked, (showReply reply).1] ++
      [z.first.getD 0, z.later, z.starts, z.ops, z.need, z.table, z.made, said, summed].map toString))

/-- One round of the simplex method alone, on the rows as they are: how it ends for a limit, in step M57 and here. -/
def corner (digits : Nat) (r : Request) : IO Unit := do
  let gs : List Con := r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  let t := start r.unknowns (gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)))
  let show57 := match (Gauge.plain digits).settle 1000 t () with
    | .ok ((.reached _, _), _) => "reached"
    | .ok ((.clash .., _), _) => "clash"
    | .ok ((.spent, _), _) => "spent"
    | .error (h, _) => showStep h
  let show76 := match (Meter.plain digits).solve 1000 t () with
    | .ok ((.reached _, _), _) => "reached"
    | .ok ((.clash .., _), _) => "clash"
    | .ok ((.spent, _), _) => "spent"
    | .error (h, _) => showHalt h
  IO.println ("\t".intercalate [r.name, toString (M57Bits.Tab.size t), show57, show76])

end M76Measure

def main (args : List String) : IO Unit := do
  match args with
  | [file, "sizes"] => for r in ← M76Measure.requests file do M76Measure.sizes r
  | [file, "corner", d] => for r in ← M76Measure.requests file do M76Measure.corner (← IO.ofExcept (M76Measure.number d)) r
  | [file, way] => for r in ← M76Measure.requests file do M76Measure.run (← IO.ofExcept (M76Measure.Way.read way)) r
  | _ => throw (.userError "m76 FILE old|m57-DIGITS|m76-DIGITS, m76 FILE sizes, or m76 FILE corner DIGITS")
