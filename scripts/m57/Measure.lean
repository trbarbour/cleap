import Cleap.Bridge.M21Client
import Cleap.Bridge.M57Bits

/-!
# The measurement of step M57 (doc/TASK-LEAN-AFTER-692.md, M57)

`m57 FILE WAY` runs a finder on each request of FILE, on the rows that Lean builds from the original term. WAY is `old`, step M30's finder, or a number of
binary digits, the finder of `M57Bits`. A line of the output: the name, the value, the reply, rounds, simplex steps, facts, microseconds, and the
evidence: a derivation in the text of step M23, a point, or the reason of the stop.

`m57 FILE sizes` gives the numbers instead: the name, the value, the reply or its reason, the operations, the largest bound, the longest number that was made, the
largest difference between the two for one pivot and for one comparison of ratios, the divisions with a remainder, and the longest number in the guards and in a
table. `m57 FILE corner DIGITS` does that for the simplex method alone, with the microseconds of a run without notes at the end. It takes the rows as they are.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Limits Work Tab start)
open Cleap.Bridge.M57Bits (Gauge Op Run Halt len longest)
open Cleap.Bridge

namespace M57Measure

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
  return (r, (t1 - t0) / 1000)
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

def showHalt : Halt → String × String
  | .long need => ("stopped", s!"long {need}")
  | .zero => ("stopped", "zero")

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

def run (way : Option Nat) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let ((reply, w), t) ← timed fun _ => match way with
    | none => let (r, w) := M30Bound.find {} n gs; (showReply r, some w)
    | some digits => match M57Bits.find (Gauge.plain digits) () {} n gs with
      | .ok ((r, w), _) => (showReply r, some w)
      | .error (h, _) => (showHalt h, none)
  let w := w.getD ⟨0, 0, 0⟩
  IO.println ("\t".intercalate [r.name, r.asked, reply.1, toString w.rounds, toString w.pivots, toString w.facts, toString t, reply.2])

/-! ## The size of the numbers -/

structure Peak where
  ops : Nat := 0
  need : Nat := 0
  made : Nat := 0
  pivotGap : Nat := 0
  ratioGap : Nat := 0
  inexact : Nat := 0
  table : Nat := 0

/-- The divisions of a pivot that leave a remainder. The products are made again here. -/
def remainders (t : Tab) (p : M30Bound.Eqn) (q : Nat) : Nat :=
  let a := p.entries.getD q 0
  ((M57Bits.others t p).map fun r =>
    let b := r.entries.getD q 0
    (((r.const, p.const) :: r.entries.zip p.entries).filter fun (x, y) => (x * a - b * y) % t.den ≠ 0).length).sum

def Peak.see (op : Op) (z : Peak) : Peak :=
  let made := longest op.touched
  let z := { z with ops := z.ops + 1, need := max op.need z.need, made := max made z.made }
  match op with
  | .pivot t p q => { z with pivotGap := max (op.need - made) z.pivotGap, inexact := z.inexact + remainders t p q,
                             table := max (M57Bits.Tab.size (t.pivot p q)) (max (M57Bits.Tab.size t) z.table) }
  | .ratio .. => { z with ratioGap := max (op.need - made) z.ratioGap }

def Peak.show (z : Peak) : List String := [z.ops, z.need, z.made, z.pivotGap, z.ratioGap, z.inexact].map toString

def guardSize (gs : List Con) : Nat := longest (gs.flatMap fun c => c.k :: c.cs)

def everything : Gauge Peak := ⟨1000000, Peak.see⟩

/-- The rounds of `M57Bits.find` again, to see the table that each round starts with. A round can end before its first operation, and `Peak.see` notes only
operations. -/
def walk (n : Nat) (gs : List Con) (limit : Nat) : Nat → Nat → M30Bound.State → Peak → Peak
  | 0, _, _, z => z
  | k + 1, fuel, st, z =>
    let t := start n st.facts
    match everything.settle fuel t { z with table := max (M57Bits.Tab.size t) z.table } with
    | .ok ((.reached t, fuel), z) => match (t.corner n).bind (M30Bound.tryPoint n gs) with
      | some _ => z
      | none => match everything.bounds n gs limit (List.range n) fuel t st z with
        | .ok ((.inr st', fuel), z) =>
          let st' := (M30Bound.cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st'
          if st'.facts.length = st.facts.length then z else walk n gs limit k fuel st' z
        | .ok ((.inl _, _), z) | .error (_, z) => z
    | .ok (_, z) | .error (_, z) => z

def sizes (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let (reply, z) := match M57Bits.find everything {} {} n gs with
    | .ok ((r, _), z) => ((showReply r).1, z)
    | .error (h, z) => ((showHalt h).2, z)
  let lim : Limits := {}
  let w := walk n gs lim.facts lim.rounds lim.pivots ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩ {}
  unless w.show = z.show do throw (.userError s!"{r.name}: the walk has other operations")
  IO.println ("\t".intercalate ([r.name, r.asked, reply] ++ z.show ++ [toString (guardSize gs), toString w.table]))

/-- The simplex method of one round: a corner, then the largest value of each unknown. -/
def corner {σ : Type} (g : Gauge σ) (n : Nat) (gs : List Con) (s : σ) : String × σ :=
  match g.settle 1000 (start n (gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)))) s with
  | .error (h, s) => ((showHalt h).2, s)
  | .ok ((.spent, _), s) => ("spent", s)
  | .ok ((.clash .., _), s) => ("clash", s)
  | .ok ((.reached t, fuel), s) => go (List.range n) fuel t s
where
  go : List Nat → Nat → Tab → σ → String × σ
    | [], _, _, s => ("reached", s)
    | j :: js, fuel, t, s => match g.bound j fuel t s with
      | .error (h, s) => ((showHalt h).2, s)
      | .ok ((.spent, _), s) => ("spent", s)
      | .ok ((.unbounded t, fuel), s) => go js fuel t s
      | .ok ((.bounded t _, fuel), s) => go js fuel t s

def corners (digits : Nat) (r : Request) : IO Unit := do
  let gs : List Con := r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  let first := M57Bits.Tab.size (start r.unknowns (gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k))))
  let (reply, z) := corner ⟨digits, Peak.see⟩ r.unknowns gs { table := first }
  let (again, t) ← timed fun _ => (corner (Gauge.plain digits) r.unknowns gs ()).1
  unless again = reply do throw (.userError s!"{r.name}: {reply} and {again}")
  IO.println ("\t".intercalate ([r.name, r.asked, reply] ++ z.show ++ [toString (guardSize gs), toString z.table, toString t]))

end M57Measure

def main (args : List String) : IO Unit := do
  match args with
  | [file, "old"] => for r in ← M57Measure.requests file do M57Measure.run none r
  | [file, "sizes"] => for r in ← M57Measure.requests file do M57Measure.sizes r
  | [file, "corner", d] => for r in ← M57Measure.requests file do M57Measure.corners (← IO.ofExcept (M57Measure.number d)) r
  | [file, d] => for r in ← M57Measure.requests file do M57Measure.run (some (← IO.ofExcept (M57Measure.number d))) r
  | _ => throw (.userError "m57 FILE old|DIGITS, m57 FILE sizes, or m57 FILE corner DIGITS")
